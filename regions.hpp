// Included by life64.cpp in namespace life64. The region language uses an
// integer lattice chosen from observations, with a translating origin. A
// record describes a point, a row, or a triangle in that lattice. No fixture
// coordinates, growth rates, speeds, or Life object catalogue are needed.
#pragma once
namespace regions {
using recurrence::Reject;
using recurrence::need;
constexpr int maxPeriod=2048;
constexpr int maxCoordinate=32000000;
constexpr int maxCap=1000000;

template<class Z> struct VecOf {
    Z x,y;
    VecOf operator+(const VecOf& b) const {return {x+b.x,y+b.y};}
    VecOf operator-(const VecOf& b) const {return {x-b.x,y-b.y};}
};
using Vec=VecOf<Wide>;
inline Vec scaled(Pt a,Wide k) {return {a.x*k,a.y*k};}
inline VecOf<Big> scaled(Pt a,const Big& k) {return {a.x*k,a.y*k};}
inline Pt scale(Pt a,int k) {return {a.x*k,a.y*k};}
template<class Z=Wide> inline VecOf<Z> wide(Pt a) {return {a.x,a.y};}
template<class Z> inline Z cross(const VecOf<Z>& a,const VecOf<Z>& b) {return a.x*b.y-a.y*b.x;}
inline I det(Pt a,Pt b) {return I(a.x)*b.y-I(a.y)*b.x;}
inline int norm(Pt p) {return std::max(std::abs(p.x),std::abs(p.y));}
inline I l1(Pt p) {return std::abs(I(p.x))+std::abs(I(p.y));}
inline bool inside(Pt a,int k) {
    return -k<=a.x && a.x<=k && -k<=a.y && a.y<=k;
}
template<class Z> inline Z floorDiv(Z x,I d) {
    // d > 0. Match Euclidean quotient, including at negative coordinates.
    return x/d - (x%d<0);
}
template<class Z> inline Z index(Z q) {return q<0 ? -1-q : q;}
template<class Z> inline int sign(Z q) {return q<0 ? -1 : 1;}

struct Key {
    Pt base; // point at the two clipped tile indices, in physical coordinates
    int band; // 0 = bulk; nonzero = one outer diagonal
    bool operator==(const Key&) const = default;
    bool operator<(const Key& b) const {
        return std::tie(band,base.y,base.x)<std::tie(b.band,b.base.y,b.base.x);
    }
};

struct Chart {
    Pt origin{},u{},v{},drift{};
    int hx=0,hy=0;
    I d=0;

    int pad() const {return hx+hy+4;}
    void validate(int p) {
        need(p>0 && p<=maxPeriod && inside(origin,maxCoordinate));
        need(inside(u,2*p) && inside(v,2*p) && inside(drift,p));
        need(hx>=0 && hx<=maxCap && hy>=0 && hy<=maxCap);
        d=det(u,v);
        // A unit Moore neighborhood, and also a change of origin at the
        // phase wrap, move by at most one tile per lattice coordinate.
        need(d>0 && l1(u)<=d && l1(v)<=d);
        need(std::abs(det(drift,v))<=d && std::abs(det(u,drift))<=d);
    }
    std::pair<I,I> tile(Pt p) const {
        Pt a=p-origin;
        return {floorDiv(det(a,v),d),floorDiv(det(u,a),d)};
    }
    // In the fixed-width instantiation |x|,|y| <= 2^66 suffices even
    // for the cofactor products. Big queries have no width restriction.
    template<class Z=Wide>
    std::optional<Key> key(std::type_identity_t<Z> x,std::type_identity_t<Z> y,
                          std::type_identity_t<Z> n) const {
        VecOf<Z> b=VecOf<Z>{x,y}-scaled(drift,n);
        VecOf<Z> a=b-wide<Z>(origin);
        Z i=floorDiv(cross(a,wide<Z>(v)),d), j=floorDiv(cross(wide<Z>(u),a),d);
        Z z=std::max<Z>(0,index(i)+index(j)-n-pad());
        if(z>INT32_MAX) return {};
        Z ci=std::clamp<Z>(i,-1-hx,hx),cj=std::clamp<Z>(j,-1-hy,hy);
        VecOf<Z> base=b-scaled(u,i-ci)-scaled(v,j-cj);
        constexpr I boundBase=INT32_MAX-maxCoordinate;
        if(base.x< -boundBase || base.x>boundBase || base.y< -boundBase || base.y>boundBase) return {};
        return Key{{int(base.x),int(base.y)},int(z)};
    }
};

// At cycle n, a term contains origin + i*a + j*b with i,j >= 0.
// dim=1 means j=0 and i<=last; dim=2 means i+j<=last.
template<class Z> struct TermOf {
    VecOf<Z> origin;
    Pt a{},b{};
    Z last=0;
    int dim=0;
    template<class Emit> void each(Emit& emit) const {
        for(Z i=0;i<=last;++i) {
            VecOf<Z> first=origin+scaled(a,i);
            for(Z j=0;j<=(dim==2?last-i:0);++j)
                emit(first.x+j*b.x,first.y+j*b.y);
        }
    }
};

using Term=TermOf<Wide>;

// Each saturated coordinate contributes a free nonnegative integer;
// the band either constrains their sum exactly or puts an upper bound on it.
template<class Z=Wide>
inline TermOf<Z> expand(const Chart& c,const Key& key,std::type_identity_t<Z> n) {
    auto [i,j]=c.tile(key.base);
    I ci=index(i),cj=index(j);
    need(ci<=c.hx && cj<=c.hy && key.band>=0);
    Pt dir[2]{};
    int free=0;
    if(ci==c.hx) dir[free++]=scale(c.u,sign(i));
    if(cj==c.hy) dir[free++]=scale(c.v,sign(j));
    Z h=n+c.pad()+key.band-ci-cj;
    VecOf<Z> start=wide<Z>(key.base)+scaled(c.drift,n);
    if(!key.band) return {start,dir[0],dir[1],free?h:0,free};
    need(free>0);
    if(free==1) return {start+scaled(dir[0],h)};
    return {start+scaled(dir[1],h),dir[0]-dir[1],{},h,1};
}

struct Polynomial {
    // Constant and first two forward differences, all nonnegative.
    Wide base=0,first=0,second=0;
    void add(const Term& a) {
        if(a.dim==2) {
            base+=(a.last+1)*(a.last+2)/2;
            first+=a.last+2;
            ++second;
        } else if(a.dim==1) {
            base+=a.last+1;
            ++first;
        } else ++base;
    }
    static Wide choose2(Wide n) {return n%2 ? n*((n-1)/2) : (n/2)*(n-1);}
    bool fits(Wide n) const {
        Wide left=std::numeric_limits<Wide>::max()-base;
        if(n && first>left/n) return false;
        left-=first*n;
        Wide pairs=choose2(n);
        return !pairs || second<=left/pairs;
    }
    Wide eval(Wide n) const {return base+first*n+second*choose2(n);}
    Big eval(const Big& n) const {return base+first*n+second*(n*(n-1)/2);}
};

#include "separate.hpp"
struct Phase {
    int extra=0;
    std::vector<Key> live;
    Polynomial count;
    template<class Z=Wide>
    bool at(const Chart& c,std::type_identity_t<Z> x,std::type_identity_t<Z> y,
            std::type_identity_t<Z> n) const {
        auto k=c.key<Z>(x,y,n);
        return k && std::binary_search(live.begin(),live.end(),*k);
    }
    // Every observed live point has its key. Equality of cardinalities
    // catches *all* extra cells, including distant unseen or dead sites.
    void learn(const Chart& c,const Board& b) {
        auto pts=unpack(b);
        std::vector<Key> obs;
        obs.reserve(pts.size());
        for(Pt p:pts) {
            auto k=c.key(p.x,p.y,0);
            need(k.has_value());
            obs.push_back(*k);
        }
        std::sort(obs.begin(),obs.end());
        auto end=std::unique(obs.begin(),obs.end());
        live.assign(obs.begin(),end);
        for(auto& k:live) count.add(expand(c,k,0));
        need(count.base==Wide(pts.size()) && count.second>0);
    }
    void match(const Chart& c,const Board& b,Wide n) const {
        need(count.eval(n)==population(b));
        for(auto q:unpack(b)) need(at(c,q.x,q.y,n));
    }
};

#include "mosaic.hpp"
#include "paths.hpp"
#include "contact.hpp"

// No geometric hypothesis from discovery is trusted. This is also the
// SCR2 replay path. One complete period plus its endpoint suffices.
inline std::shared_ptr<Program> certify(Board b,Chart c,int p,int t,std::size_t budget,
                                        const std::vector<Cut>& cuts={}) {
    c.validate(p);
    auto out=std::make_shared<Program>();
    out->c=c; out->p=p;
    out->phase.reserve(p);
    Stepper sim;
    need(cuts.size()<=32);
    out->layers.reserve(cuts.size());
    std::size_t bytes=out->bytes();
    bool paths=!cuts.empty() && cuts.front().path.has_value();
    bool touch=paths && cuts.front().path->contact;
    for(auto& a:cuts) {
        need(paths==a.path.has_value() && inside(a.delta,p));
        if(paths) need(a.path->contact==touch);
        if(!paths) {
            need(inside(a.normal,2048) && a.normal!=Pt{});
            for(const auto& old:out->layers)
                need(project(a.delta,old.cut.normal)<=project(old.cut.delta,old.cut.normal));
        }
        auto [high,rest]=split(b,a);
        out->layers.push_back(paths?verifyMotion(std::move(high),a,c,p,bytes,budget):
                                    verifyLayer(high,rest,a,c,p,bytes,budget));
        b=std::move(rest);
    }
    for(int r=0;r<p;++r) {
        need(population(b)<=2000000);
        auto& f=out->phase.emplace_back();
        f.learn(c,b);
        if(touch) checkContact(c,f,r,out->layers);
        else if(paths) checkPaths(c,f,r,out->layers);
        for(auto& layer:out->layers) f.extra+=int(layer.plane[r].count);
        auto total=f.count;
        total.base+=f.extra;
        need(total.fits((Wide(UINT64_MAX)-t-r)/p));
        bytes+=f.live.capacity()*sizeof(Key);
        need(bytes<=budget);
        sim.step(b);
    }
    out->phase[0].match(c,b,1);
    need(out->bytes()<=budget);
    return out;
}

#include "encounter_check.hpp"

struct Certificate {
    std::optional<Meeting> meeting;
    int base=0,p=0;
    Chart c;
    std::vector<Cut> cuts;
    std::vector<Wall> walls;
    static Chart chart(std::istream& in,int p) {
        Chart c;
        for(Pt* a:{&c.origin,&c.u,&c.v,&c.drift}) need(bool(in>>a->x>>a->y));
        need(bool(in>>c.hx>>c.hy));
        c.validate(p);
        return c;
    }
    explicit Certificate(std::istream& in,std::string tag={}) {
        if(tag.empty()) need(bool(in>>tag));
        if(tag=="SCM7" || tag=="SCT8") {
            int n;
            need(bool(in>>base>>p>>n) && 0<=base && base<=10000000 &&
                 0<p && p<=maxPeriod && 2<=n && n<=maxParts);
            walls.resize(n-1);
            for(auto& w:walls) {
                if(tag=="SCT8") need(bool(in>>w.left));
                need(bool(in>>w.h.x>>w.h.y>>w.level>>w.upperRate>>w.lowerRate));
                w.validate();
            }
            walk(walls,[](const Wall&,int,int,int){});
            return;
        }
        if(tag=="SCX11") {
            meeting=Meeting::read(in);
            need(bool(in>>tag) && tag=="SCR2");
        } else if(tag=="SCL4" || tag=="SCP9" || tag=="SCJ10") {
            int n;
            need(bool(in>>n) && n>0 && n<=32);
            cuts.resize(n);
            for(auto& a:cuts) {
                if(tag=="SCL4") need(bool(in>>a.normal.x>>a.normal.y>>a.level>>a.delta.x>>a.delta.y));
                else {
                    Path& s=a.path.emplace();
                    s.contact=tag=="SCJ10";
                    need(bool(in>>s.low.x>>s.low.y>>s.high.x>>s.high.y>>a.delta.x>>a.delta.y
                                >>s.stride>>s.axes.x>>s.axes.y>>s.lead));
                }
            }
            need(bool(in>>tag));
        }
        need(bool(in>>base>>p) && tag=="SCR2" && base>=0 && base<=10000000);
        c=chart(in,p);
    }
    static void weights(std::istream& in,const Piece& pc) {
        for(const auto& a:pc.phase) {
            std::string x,y,z;
            need(bool(in>>x>>y>>z));
            need(x==decimal(a.count.base) && y==decimal(a.count.first) && z==decimal(a.count.second));
        }
    }
    std::shared_ptr<Program> replay(const Board& b,std::istream& in,std::size_t budget) const {
        std::shared_ptr<Program> out;
        if(walls.empty()) {
            out=meeting ? certifyMeeting(b,c,p,base,budget,*meeting)
                        : certify(b,c,p,base,budget,cuts);
            weights(in,*out);
        } else {
            std::vector<Piece> parts;
            std::size_t left=budget;
            for(auto& group:partition(b,walls)) {
                std::string tag;
                int begin,period;
                need(bool(in>>tag>>begin>>period) && tag=="SCR2" && !begin && period==p);
                auto leaf=certify(std::move(group),chart(in,p),p,base,left);
                weights(in,*leaf);
                left-=leaf->storage();
                parts.emplace_back(std::move(*leaf));
            }
            out=assemble(std::move(parts),walls,base,p,budget);
        }
        std::string extra;
        need(!(in>>extra));
        return out;
    }
};

// --- Discovery only. A miss here cannot make a bad index pass certify(). ---
struct Basis {
    Pt drift,u,v;
    int score;
};
inline Pt center(const Board& b) {
    Pt lo{INT32_MAX,INT32_MAX},hi{INT32_MIN,INT32_MIN};
    for(auto p:unpack(b)) {
        lo={std::min(lo.x,p.x),std::min(lo.y,p.y)};
        hi={std::max(hi.x,p.x),std::max(hi.y,p.y)};
    }
    return {(lo.x+hi.x)/2,(lo.y+hi.y)/2};
}
inline std::vector<Basis> candidates(const Board& a,const Board& b,int p) {
    // Supporting points in multiple directions give candidate velocities
    // of the vertices. Do not assume a diamond, a stationary center, a
    // specific direction, a lattice index or a known spaceship speed.
    std::vector<Pt> speeds;
    auto add=[&](Pt x) {
        if(inside(x,p) && std::find(speeds.begin(),speeds.end(),x)==speeds.end())
            speeds.push_back(x);
    };
    auto x=unpack(a),y=unpack(b);
    if(x.empty() || y.empty()) return {};
    for(int i=-3;i<=3;++i) for(int j=-3;j<=3;++j) if(std::gcd(i,j)==1) {
        auto less=[&](Pt s,Pt t){
            I ds=I(s.x)*i+I(s.y)*j,dt=I(t.x)*i+I(t.y)*j;
            return ds!=dt ? ds<dt : std::tie(s.x,s.y)<std::tie(t.x,t.y);
        };
        add(*std::max_element(y.begin(),y.end(),less)-*std::max_element(x.begin(),x.end(),less));
    }
    if(speeds.size()<3 || speeds.size()>10) return {};
    std::vector<Pt> centers{{0,0}};
    for(Pt x0:speeds) if(x0!=Pt{}) centers.push_back(x0);
    for(Pt s:speeds) for(Pt t:speeds) {
        Pt both=s+t;
        if(both.x%2 || both.y%2) continue;
        Pt m{both.x/2,both.y/2};
        if(std::find(centers.begin(),centers.end(),m)==centers.end()) centers.push_back(m);
    }
    std::vector<Basis> out;
    for(auto c:centers) {
        std::vector<Pt> dirs;
        for(auto s:speeds) {
            Pt v=s-c;
            if(v==Pt{}) continue;
            if(v.x<0 || (!v.x && v.y<0)) v=Pt{}-v;
            if(std::find(dirs.begin(),dirs.end(),v)==dirs.end()) dirs.push_back(v);
        }
        for(auto u:dirs) for(auto v:dirs) {
            I d=det(u,v);
            if(d<=0 || l1(u)>d || l1(v)>d ||
                std::abs(det(c,v))>d || std::abs(det(u,c))>d) continue;
            int score=0;
            for(Pt s:speeds) {
                Pt dv=s-c;
                if(dv==Pt{} || dv==u || dv==v || dv==Pt{}-u || dv==Pt{}-v) ++score;
            }
            if(score>=3) out.push_back({c,u,v,score});
        }
    }
    std::stable_sort(out.begin(),out.end(),[](auto& l,auto& r){return l.score>r.score;});
    if(out.size()>24) out.resize(24);
    return out;
}

// The two frames are a full period apart. If a saturated index can be
// shifted outward, its occupancy cannot change. Each discrepancy yields
// a necessary lower bound on a cap. An unshifted discrepancy constrains
// the sum of the caps in the opposite direction.
inline bool inferCaps(Chart& c,const Board& a,const Board& b) {
    I x=c.hx,y=c.hy,limit=INT32_MAX;
    for(Pt q:unpack(a)) {
        auto [i,j]=c.tile(q);
        Pt p=q+c.drift;
        if(!at(b,p+scale(c.u,sign(i)))) x=std::max(x,index(i)+1);
        if(!at(b,p+scale(c.v,sign(j)))) y=std::max(y,index(j)+1);
        if(!at(b,p)) limit=std::min(limit,index(i)+index(j));
        if(x+y+4>=limit) return false;
    }
    for(Pt p:unpack(b)) {
        Pt q=p-c.drift;
        auto [i,j]=c.tile(q);
        if(index(i) && !at(a,q-scale(c.u,sign(i)))) x=std::max(x,index(i));
        if(index(j) && !at(a,q-scale(c.v,sign(j)))) y=std::max(y,index(j));
        if(!at(a,q)) limit=std::min(limit,index(i)+index(j));
        if(x+y+4>=limit) return false;
    }
    if(x>maxCap || y>maxCap) return false;
    c.hx=int(x); c.hy=int(y);
    return true;
}

inline bool growth(const std::vector<Plane>& v,int p) {
    // A cheap filter only. In particular a long quadratic transient alone
    // is never a reason to return a certificate.
    int m=int(v.size());
    for(int t=m-1;t>=m-p;--t) {
        I d=v[t].count-2*v[t-p].count+v[t-2*p].count;
        if(d<=0 || d!=v[t-p].count-2*v[t-2*p].count+v[t-3*p].count ||
           v[t-2*p].count<15*d) return false;
    }
    return true;
}

inline std::shared_ptr<Program> layered(const Board& a,const Board& next,int p,int t,
                                        std::size_t budget) {
    if(population(a)>100000 || population(next)>180000) return {};
    Board x=a,y=next;
    std::vector<Cut> cuts;
    for(int round=0;round<32;++round) try {
        auto s=findCut(x,y,p);
        if(!s) break;
        auto [part,rest]=split(x,*s);
        cuts.push_back(*s);
        x=std::move(rest);
        y=recurrence::minus(y,recurrence::shift(part,s->delta));
        if(x.empty() || y.empty()) break;
        for(auto model:candidates(x,y,p)) {
            Chart c{center(x),model.u,model.v,model.drift};
            c.validate(p);
            Board f=x,g=y;
            bool ok=true;
            Stepper sx,sy;
            for(int r=0;r<p;++r) {
                if(!inferCaps(c,f,g)) {ok=false;break;}
                sx.step(f);sy.step(g);
            }
            if(!ok) continue;
            try {return certify(a,c,p,t,budget,cuts);}
            catch(Reject&) {}
        }
    } catch(Reject&) {break;}
    return {};
}

#include "mosaic_search.hpp"
#include "path_search.hpp"
inline bool discover(Data& data,std::size_t budget) {
    const auto& h=data.prefix;
    const int end=int(h.size());
    if(end<16 || h.empty() || h.front().count==0) return false;
    int tested=0;
    for(int p=1;p<=std::min(maxPeriod,end/4);++p) {
        if(!growth(h,p)) continue;
        if(++tested>6) break;
        int t=end-2*p;
        std::size_t charge=data.bytes;
        for(int i=t;i<end;++i) charge-=h[i].bytes();
        const auto& start=h[t].words;
        if(h[t].count>2000000) continue;
        auto bases=candidates(start,h[t+p].words,p);
        // A transient spark may perturb the original bounding box. Try
        // anchors on two later generations as well. A successful candidate
        // still has to certify the whole period starting at t.
        using Guess=std::tuple<Pt,Pt,Pt,Pt>;
        std::vector<Guess> seen;
        for(int epoch:{0,1,t}) {
            if(bases.empty() || h[epoch].words.empty()) continue;
            Pt anchor=center(h[epoch].words);
            for(auto model:bases) try {
                const auto [c,u,v,score]=model;
                (void)score;
                auto origin=anchor+scale(c,(t-epoch)/p);
                Guess guess{origin,u,v,c};
                if(std::find(seen.begin(),seen.end(),guess)!=seen.end()) continue;
                seen.push_back(guess);
                Chart chart{origin,u,v,c};
                chart.validate(p);
                // Inspect the endpoints first to reject wrong bases early.
                for(int r=0;r<p;++r) {
                    int j=r%2?p-1-r/2:r/2;
                    need(inferCaps(chart,h[t+j].words,h[t+j+p].words));
                }
                auto program=certify(start,chart,p,t,budget-charge);
                while(int(data.prefix.size())>t) data.prefix.pop_back();
                data.stop=t;
                data.reason="certified_quadratic";
                data.bytes=charge+program->bytes();
                data.area=std::move(program);
                return true;
            } catch(Reject&) {}
        }
        auto program=layered(start,h[t+p].words,p,t,budget-charge);
        if(!program) program=mosaic(h.front().words,start,h[t+p].words,p,t,budget-charge);
        if(!program) program=paths(h.front().words,start,h[t+p].words,p,t,budget-charge);
        if(program) {
            while(int(data.prefix.size())>t) data.prefix.pop_back();
            data.stop=t;
            data.reason=program->status();
            data.bytes=charge+program->bytes();
            data.area=std::move(program);
            return true;
        }
    }
    return false;
}
} // namespace regions
