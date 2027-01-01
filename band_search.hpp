// A search heuristic only. No result is trusted without a complete replay.
#pragma once
namespace bands {
struct Observation {
    Plane state;
    std::vector<Pt> pts;
    explicit Observation(Board b):state(std::move(b)),pts(unpack(state.words)) {}
};
using Triple=std::array<Observation,3>;

inline std::vector<Pt> vertices(const Triple& t,int p) {
    std::vector<Pt> vs;
    for(int i=-3;i<=3;++i) for(int j=-3;j<=3;++j) if(std::gcd(i,j)==1) {
        auto extreme=[&](const Observation& b) {
            auto less=[&](Pt s,Pt a){
                I k=I(s.x)*i+I(s.y)*j,l=I(a.x)*i+I(a.y)*j;
                return k!=l?k<l:std::tie(s.x,s.y)<std::tie(a.x,a.y);
            };
            return *std::max_element(b.pts.begin(),b.pts.end(),less);
        };
        auto v=extreme(t[1])-extreme(t[0]);
        if(v==Pt{} || !inside(v,p) || v!=extreme(t[2])-extreme(t[1])) continue;
        if(std::find(vs.begin(),vs.end(),v)==vs.end()) vs.push_back(v);
    }
    return vs;
}

inline int magnitude(Pt v) {return std::gcd(v.x,v.y);}
inline Pt primitive(Pt v) {
    int d=magnitude(v);
    if(v.x<0 || (v.x==0 && v.y<0)) d=-d;
    return {v.x/d,v.y/d};
}

struct MotionAxis {
    Pt axis;
    int lo=0,hi=0;
    std::vector<int> speeds;
    explicit MotionAxis(Pt a):axis(a) {}
    void consider(Pt v) {
        if(det(axis,v)!=0 || magnitude(v)%magnitude(axis)) return;
        int k=axis.x?v.x/axis.x:v.y/axis.y;
        lo=std::min(lo,k);
        hi=std::max(hi,k);
        // A repeated internal front need not be on the convex hull.
        // Try integral submultiples as well as the exposed velocities.
        for(int d=1;d<=8;++d) if(k%d==0) speeds.push_back(k/d);
    }
    void finish() {
        speeds.push_back(0);
        std::sort(speeds.begin(),speeds.end());
        speeds.erase(std::unique(speeds.begin(),speeds.end()),speeds.end());
    }
};

struct Proposal {
    Grid grid;
    int left,advance,right;
    std::vector<int> vertical;
    int score;
};

inline std::vector<Proposal> hypotheses(const Triple& t,int p) {
    auto vs=vertices(t,p);
    if(vs.size()<2 || vs.size()>10) return {};
    std::vector<Pt> dirs;
    for(auto v:vs) {
        Pt a=primitive(v);
        if(std::find(dirs.begin(),dirs.end(),a)==dirs.end()) dirs.push_back(a);
    }
    std::vector<Proposal> out;
    for(Pt x:dirs) for(Pt y:dirs) if(x!=y) {
        I d=std::abs(det(x,y));
        int m=int((regions::l1(y)+d-1)/d),n=int((regions::l1(x)+d-1)/d);
        // Near-parallel directions can need a very large primitive
        // tile. Reject in 64 bits before multiplying the two int fields.
        if(I(m)*regions::norm(x)>p || I(n)*regions::norm(y)>p) continue;
        for(int sign:{1,-1}) {
            MotionAxis a(scale(x,m*sign)),b(scale(y,n));
            if(!inside(a.axis,p) || !inside(b.axis,p)) continue;
            for(auto v:vs) {a.consider(v);b.consider(v);}
            if(a.hi<=0 || a.hi<halo || b.lo>=b.hi) continue;
            a.finish();b.finish();
            for(int k:a.speeds) if(k>=halo) {
                Grid g{a.axis,b.axis};
                g.init(p);
                Pt v=scale(a.axis,k);
                int score=0;
                // Only score cells whose membership is explained by motion.
                auto& qs=t[0].pts;
                auto& next=t[1].state;
                std::size_t stride=1+qs.size()/20000;
                for(std::size_t i=0;i<qs.size();i+=stride) {
                    Pt q=qs[i],r=q+v;
                    if(next.test(r.x,r.y)) score+=next.test(q.x,q.y)?1:6;
                }
                if(score) out.push_back({g,a.lo,k,a.hi,b.speeds,score});
            }
        }
    }
    std::stable_sort(out.begin(),out.end(),[](auto& a,auto& b){return a.score>b.score;});
    return out;
}

constexpr int inf=maxAddress*2;
struct Failures {
    std::vector<int> bad;
    void finalize() {
        std::sort(bad.begin(),bad.end());
        bad.erase(std::unique(bad.begin(),bad.end()),bad.end());
    }
    int next(int start) const {
        auto a=std::lower_bound(bad.begin(),bad.end(),start);
        return a==bad.end()?inf:*a;
    }
    int before(int end) const {
        auto a=std::lower_bound(bad.begin(),bad.end(),end);
        return a==bad.begin()?-inf:*std::prev(a);
    }
};

using FailPairs=std::vector<std::array<Observation,2>>;
template<class F> inline void pairs(const Triple& t,const FailPairs* extra,F&& fn) {
    fn(t[0],t[1]);fn(t[1],t[2]);
    if(extra) for(auto& pair:*extra) fn(pair[0],pair[1]);
}
template<class F> inline void discrepancies(const Triple& t,const FailPairs* extra,Pt offset,F&& report) {
    pairs(t,extra,[&](const Observation& a,const Observation& b) {
        for(Pt p:a.pts) {
            auto z=p+offset;
            if(!b.state.test(z.x,z.y)) report(z);
        }
        for(Pt p:b.pts) {
            auto z=p-offset;
            if(!a.state.test(z.x,z.y)) report(p);
        }
    });
}

struct Infer {
    const Triple& t;
    const Proposal& prop;
    const FailPairs* extra=nullptr;
    bool initialOnly=false; // avoid treating a moving front in cycle 1 as fixed
    Model m{};
    std::vector<Failures> vertical;
    int visits=0;
    int leftEnd=-inf;
    Infer(const Triple& in,const Proposal& a):t(in),prop(a) {}
    Failures failedX(int v) {
        Failures f;
        auto off=scale(prop.grid.u,v);
        auto bad=[&](Pt p){f.bad.push_back(prop.grid.tile(p).first);};
        if(!initialOnly) discrepancies(t,extra,off,bad);
        else {
            auto compare=[&](const Observation& a,const Observation& b) {
                for(Pt p:a.pts) {
                    Pt z=p+off;
                    if(!b.state.test(z.x,z.y)) bad(z);
                }
                for(Pt p:b.pts) {
                    Pt z=p-off;
                    if(!a.state.test(z.x,z.y)) bad(p);
                }
            };
            compare(t[0],t[1]);
            if(extra) for(auto& row:*extra) compare(row[0],row[1]);
        }
        f.finalize();
        return f;
    }
    void primary() {
        int a=prop.advance,l=prop.left,r=prop.right;
        m.grid=prop.grid;
        m.advance=a;
        auto main=failedX(a);
        if(l<0) {
            auto lf=failedX(l);
            int cut=lf.next(-inf)-halo;
            need(-maxAddress<=cut && cut<=maxAddress);
            m.left.gaps.push_back({l,0,cut,halo});
            leftEnd=cut-l+halo;
        }
        int upper=inf;
        if(r>a) {
            auto rf=failedX(r);
            upper=rf.before(inf)+1;
            need(-maxAddress<=upper && upper<=maxAddress);
        }
        for(int step=0;step<64;++step) {
            int g=main.before(upper+(r>a?a:0)+halo)+1;
            g=std::max(g,leftEnd+a);
            need(-maxAddress<=g && g<=maxAddress);
            int x=g+halo-a;
            if(r>a && upper<x+a+r) {
                upper=x+a+r;
                continue;
            }
            m.cut=x;
            if(r>a) {
                // Prefer the middle of the available overlap.
                int end=main.next(upper+a+halo);
                if(end<inf) upper+=(end-a-halo-upper)/2;
                m.right.gaps.push_back({a,r,upper-r,a+halo});
            } else m.right.fixed=a;
            return;
        }
        throw Reject{};
    }
    void inspectY() {
        const auto& vs=prop.vertical;
        vertical.resize(vs.size());
        auto compare=[&](const Observation& a,const Observation& b,int sign) {
            for(Pt p:a.pts) {
                auto [x,y]=m.grid.tile(p);
                if(x<leftEnd || x>=m.cut+m.advance || (x>=m.cut-halo && x<m.cut)) continue;
                for(std::size_t j=0;j<vs.size();++j) {
                    Pt z=p+scale(m.grid.v,vs[j]*sign);
                    if(!b.state.test(z.x,z.y)) vertical[j].bad.push_back(y+(sign>0?vs[j]:0));
                }
            }
        };
        pairs(t,extra,[&](const Observation& a,const Observation& b) {
            compare(a,b,1);compare(b,a,-1);
        });
        for(auto& f:vertical) f.finalize();
    }
    // Find an ordered cover of the transverse coordinates by intervals
    // that really translate at the proposed speeds. Adjacent intervals
    // overlap by enough for both the Moore radius and a two-cycle age skew.
    bool cover(int i,int start,int baseEnd,int depth) {
        if(++visits>20000) return false;
        const auto& v=prop.vertical;
        int end=vertical[i].next(start);
        if(end==inf) return i==int(v.size())-1;
        if(!depth || i+1>=int(v.size())) return false;
        for(int j=int(v.size())-1;j>i;--j) {
            if(depth==1 && j!=int(v.size())-1) break;
            int margin=halo+2*std::max({0,v[i],-v[j]});
            if(margin>16*(v[j]-v[i])) continue;
            int low=baseEnd+v[j],high=end-margin;
            auto& f=vertical[j];
            if(j==int(v.size())-1) low=std::max(low,f.before(inf)+1);
            while(high>=low && visits<20000) {
                ++visits;
                int prev=f.before(high+margin);
                if(prev<high) {
                    int first=std::max(low,prev+1);
                    int g=j==int(v.size())-1?(first+(high-first)/2):first;
                    Gap gap{v[i],v[j],g-v[j],margin};
                    m.vertical.gaps.push_back(gap);
                    if(cover(j,g,gap.end(),depth-1)) return true;
                    m.vertical.gaps.pop_back();
                }
                if(prev<low) break;
                // Skip a contiguous run of failing target coordinates.
                auto it=std::lower_bound(f.bad.begin(),f.bad.end(),prev);
                while(it!=f.bad.begin() && *std::prev(it)+margin>=*it) --it;
                high=*it-margin;
            }
        }
        return false;
    }
    Model run(int p) {
        primary();inspectY();
        bool ok=false;
        for(int cuts=1;cuts<=maxCuts && !ok;++cuts) ok=cover(0,-inf,-maxAddress,cuts);
        need(ok);
        m.validate(p);
        return m;
    }
};
} // namespace bands
