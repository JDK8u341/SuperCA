// Included by life64.cpp inside namespace life64. No pattern or speed database.
// One word G is emitted per tick. N copies form a stack at offsets j*V.
// A finite tip can borrow, consume and return words. Its normalized state
// graph is built by exact simulation in a moving coordinate system.
#pragma once
namespace recurrence {
using Track=std::vector<Board>;
struct Reject {};
inline void need(bool ok) { if(!ok) throw Reject{}; }

inline Pt mul(Pt p,int n) { return {p.x*n,p.y*n}; }
inline Board shift(const Board& b,Pt v) {
    auto s=unpack(b);
    for(auto& p:s) p=p+v;
    return pack(std::move(s));
}
inline Board join(const Board& a,const Board& b) {
    auto v=unpack(a),u=unpack(b);
    v.insert(v.end(),u.begin(),u.end());
    auto r=pack(std::move(v));
    need(population(r)==population(a)+population(b));
    return r;
}
inline bool contains(const Board& b,const Board& sub) {
    if(sub.size()>b.size()) return false;
    auto it=b.begin();
    for(auto w:sub) {
        while(it!=b.end() && it->k<w.k) ++it;
        if(it==b.end() || it->k!=w.k || (it->bits&w.bits)!=w.bits) return false;
    }
    return true;
}
inline Board minus(const Board& b,const Board& sub) {
    need(contains(b,sub));
    Board r;
    auto it=sub.begin();
    for(auto w:b) {
        if(it!=sub.end() && it->k==w.k) { w.bits^=it->bits; ++it; }
        if(w.bits) r.push_back(w);
    }
    return r;
}
inline Pt translation(const Board& b,const Board& end) {
    need(!b.empty() && population(b)==population(end));
    Pt v=unpack(end).front()-unpack(b).front();
    need(shift(b,v)==end);
    return v;
}
inline int dot(Pt p,Pt q) {return p.x*q.x+p.y*q.y;}
constexpr Pt axes[]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}};
struct Ray {
    Pt e;
    Pt vec(int d) const {return mul(e,d);}
    Board move(const Board& b,int d) const {return shift(b,vec(d));}
    int scalar(Pt p) const {
        int x=dot(p,e)/dot(e,e);
        need(p==vec(x));
        return x;
    }
    // Smallest scalar translation of b for which the projected radius-1
    // neighborhoods are disjoint, with a behind b. Larger shifts are safe.
    int separation(const Track& a,const Track& b) const {
        need(a.size()==b.size() && !a.empty());
        int gap=INT32_MIN;
        for(std::size_t t=0;t<a.size();++t) {
            need(!a[t].empty() && !b[t].empty());
            int hi=INT32_MIN,lo=INT32_MAX;
            for(auto p:unpack(a[t])) hi=std::max(hi,dot(p,e));
            for(auto p:unpack(b[t])) lo=std::min(lo,dot(p,e));
            gap=std::max(gap,hi-lo);
        }
        int norm=dot(e,e);
        // floor(gap/norm) + 3, since norm = |ex|+|ey| for these axes.
        return (gap-(gap<0?norm-1:0))/norm+3;
    }
};
inline Board evolve(Board b,int p,Track* out=nullptr) {
    Stepper sim;
    for(int i=0;i<p;++i) {
        need(b.size()<=8192);
        if(out) out->push_back(b);
        sim.step(b);
    }
    return b;
}

template<class Z,class Tick> struct LayoutOf {
    int core=-1,tip=-1,ship=-1,tail=-1;
    Z shipAt=0,tipAt=0;
    Tick copies=0;
};
using Layout=LayoutOf<Wide,U>;
// Combine two strides of the geometric clock. A stride q represents
// an elapsed multiple of the first interval. Appending r more such
// intervals scales their duration by (1+gain*q). See GeoSkip.skip_exact.
inline Big skip(const Big& bound,I gain) {
    std::vector<Big> powers;
    for(Big k=1;k<=bound;) {
        auto twice=k+k+k*k*gain;
        powers.push_back(std::move(k));
        k=std::move(twice);
    }
    Big x;
    for(auto i=powers.rbegin();i!=powers.rend();++i) {
        auto y=x+*i+x*(*i)*gain;
        if(y<=bound) x=std::move(y);
    }
    return x;
}

struct Program {
    Pt axis{};
    int boundary=0;
    int p=0,phases=0,g=0,w=0;
    int rise=0,split=0,lead=0,loop=0,loss=0,close=0;
    I loops=0,factor=0,firstTicks=0,extra=0;
    std::vector<int> cut; // train length relative to n, after borrowing
    // Offset zero is the discovered checkpoint, not necessarily generation 0.
    template<class Z=Wide,class Tick=U> LayoutOf<Z,Tick> locate(std::type_identity_t<Tick> dt) const {
        Z ticks=dt/p, n=rise;
        const int r=int(dt%p);
        if constexpr(std::is_same_v<Z,Big>) {
            const auto q=skip(ticks/firstTicks,factor-1);
            ticks-=q*firstTicks;
            n+=q*extra;
        } else {
            // At most one round per input bit on the fixed-width path.
            Z span=firstTicks;
            while(ticks>=span) {
                ticks-=span;
                n+=span*w/(g-w);
                span*=factor;
            }
        }
        LayoutOf<Z,Tick> u;
        const Z turns=loops+(n-rise)/loss;
        const Z start=n+lead+turns*loop;
        if(ticks>=start) u.tail=int(ticks-start)*p+r;
        else u.core=int(ticks%phases)*p+r;
        if(ticks<n) u.copies=Tick(ticks);
        else if(ticks<start) {
            Z step=ticks-n;
            Z k=step<lead?0:(step-lead)/loop;
            int i=int(step-k*loop);
            u.copies=Tick(n+cut[i]-k*loss);
            u.tip=i*p+r;
            u.tipAt=Z(u.copies)*g;
        }
        if(ticks<n || ticks>=n+split) {
            u.ship=r;
            u.shipAt=(n-rise)*(g-w)+ticks*w;
        }
        return u;
    }
    std::string describe(int base) const {
        std::ostringstream s;
        s<<"geometric base="<<base<<" tick="<<p<<" core_phases="<<phases
         <<" packet=("<<g*axis.x<<","<<g*axis.y<<") ship=("<<w*axis.x<<","<<w*axis.y<<")"
         <<" rise="<<rise<<" detach="<<split<<" lead="<<lead
         <<" loop="<<loop<<" consumed="<<loss<<" loops="<<loops
         <<" close="<<close<<" first_interval="<<firstTicks*p
         <<" factor="<<factor<<" next_R="<<factor<<"*R"
         <<((firstTicks*p-(factor-1)*base)>=0?"+":"")<<firstTicks*p-(factor-1)*base;
        return s.str();
    }
    void write(std::ostream& out,int base) const {
        out<<"SCG1 "<<base<<" "<<axis.x<<" "<<axis.y<<" "<<boundary<<" "
           <<p<<" "<<phases<<" "<<split<<" "<<lead<<" "<<loop<<"\n"
           <<describe(base)<<"\n";
    }
};

// A proposal has no authority to set a future cell, a velocity or a factor.
// All velocities, transitions and coefficients are derived from Life itself.
struct Seed {
    Ray ray;
    Board core,ship,word;
    int p,phases;
};
struct Edge {
    Board before; // normalized tip at the start before borrowing
    Track frames;
    int offset=0; // number of packets beyond n after borrowing
    int delta=0;  // number beyond n at the start
};
struct Builder {
    const Seed& seed;
    Ray ray;
    Program m;
    Track core,ship,word,tail;
    std::vector<Edge> path;
    Board entry;
    explicit Builder(const Seed& s):seed(s),ray(s.ray) {
        m.axis=ray.e; m.p=s.p; m.phases=s.phases;
    }
    void primitives(const Board& b) {
        need(m.p>=1 && m.p<=1024 && m.phases>=1 && m.phases*m.p<=1024);
        need(join(seed.core,seed.ship)==b && !seed.word.empty());
        m.boundary=INT32_MAX;
        for(auto q:unpack(seed.ship)) m.boundary=std::min(m.boundary,dot(q,ray.e));
        for(auto q:unpack(seed.core)) need(dot(q,ray.e)<m.boundary);
        const auto& G=seed.word;
        m.g=ray.scalar(translation(G,evolve(G,m.p,&word)));
        m.w=ray.scalar(translation(seed.ship,evolve(seed.ship,m.p,&ship)));
        need(m.g>m.w && m.w>0);
        need(ray.separation(word,word)<=m.g);
        auto c=seed.core;
        for(int i=0;i<m.phases;++i) {
            Track one;
            c=minus(evolve(c,m.p,&one),G);
            need(ray.separation(one,word)<=0 && ray.separation(one,ship)<=0);
            core.insert(core.end(),std::make_move_iterator(one.begin()),std::make_move_iterator(one.end()));
        }
        need(c==seed.core);
        // At tick j the last word is at (j-1)*g, and the ship is at j*w.
        int safe=ray.separation(word,ship);
        m.rise=std::max(1,(m.g-safe)/(m.g-m.w)+1);
        need(m.rise<=1000000);
        if(m.rise>1) need(m.g-(m.rise-1)*(m.g-m.w)>=safe);
    }

    // Normalize the state at the right end, without simulating the stack.
    // Borrow r packets until the next outside packet cannot influence us.
    // After one tick the outside length increases by one, then any leading
    // copies in the residual can be pushed back by exact set subtraction.
    Board step(Board h,int& delta) {
        Edge e;
        e.before=h; e.delta=delta;
        Board end;
        for(int r=0;;++r) {
            need(r<=8 && !h.empty() && population(h)<=4096);
            e.frames.clear();
            end=evolve(h,m.p,&e.frames);
            if(ray.separation(word,e.frames)<=m.g) break;
            h=join(seed.word,ray.move(h,m.g));
            --delta;
        }
        e.offset=delta;
        m.cut.push_back(delta);
        path.push_back(std::move(e));
        ++delta;
        h=ray.move(end,-m.g);
        while(contains(h,seed.word)) {
            h=ray.move(minus(h,seed.word),-m.g);
            ++delta;
            need(delta<10000);
        }
        need(!h.empty());
        return h;
    }

    void infer() {
        // At the end of the free run N=n. The ship in the train's frame
        // is the same for all later rounds by construction of n.
        int delta=0;
        auto h=ray.move(seed.ship,-m.rise*(m.g-m.w));
        const int maxSteps=std::min(512,32768/m.p);
        for(int i=0;i<maxSteps;++i) {
            int rel=-m.rise*(m.g-m.w)+i*m.w-delta*m.g;
            if(!m.split && i>0 && population(h)>population(seed.ship)) {
                auto out=ray.move(seed.ship,rel);
                if(contains(h,out)) {
                    auto rest=minus(h,out);
                    if(ray.separation(Track{rest},Track{out})<=0) {
                        m.split=i;
                        h=std::move(rest);
                    }
                }
            }
            if(m.split) {
                for(int j=m.split;j<i;++j) if(path[j].before==h && path[j].delta>delta) {
                    m.lead=j; m.loop=i-j; m.loss=path[j].delta-delta;
                    entry=h;
                    return;
                }
            }
            h=step(std::move(h),delta);
        }
        throw Reject{};
    }

    // A proof file gives only a proposed split and two loop boundaries.
    // Reconstruct the path from scratch. No state matching search and no
    // saved phase data or fitted coefficients are trusted in this mode.
    void replayPath(int split,int lead,int loop) {
        need(split>0 && split<=lead && lead<=512 && loop>0 && loop<=512);
        need(lead+loop<=std::min(512,32768/m.p));
        int delta=0;
        Board h=ray.move(seed.ship,-m.rise*(m.g-m.w));
        for(int i=0;i<lead+loop;++i) {
            if(i==split) {
                int rel=-m.rise*(m.g-m.w)+i*m.w-delta*m.g;
                h=minus(h,ray.move(seed.ship,rel));
                need(!h.empty());
            }
            h=step(std::move(h),delta);
        }
        need(path[lead].before==h && path[lead].delta>delta);
        m.split=split; m.lead=lead; m.loop=loop;
        m.loss=path[lead].delta-delta;
        entry=std::move(h);
    }

    // Discharge the induction for the entire infinite family. In the
    // repeated loop the last iteration has the fewest outside packets,
    // and the first has the smallest gap to the detached ship.
    void verify() {
        need(m.split>0 && m.lead>=m.split && m.loop>0 && m.loss>0);
        const int start=m.rise+path[m.lead].delta;
        m.loops=(start-1)/m.loss;
        for(int i=0;i<int(path.size());++i) {
            const auto& e=path[i];
            int outside=m.rise+e.offset;
            need(outside>=1);
            if(i>=m.lead) m.loops=std::min<I>(m.loops,1+(outside-1)/m.loss);
            if(i>=m.split) {
                int relative=-m.rise*(m.g-m.w)+i*m.w-e.offset*m.g;
                need(ray.separation(e.frames,ship)<=relative);
            }
        }
        need(m.loops>=1);
        int left=int(start-m.loops*m.loss);
        need(left>=1 && left<=128);
        I tick=m.rise+m.lead+m.loops*m.loop;
        Board b=core[(tick%m.phases)*m.p];
        for(int i=0;i<left;++i) b=join(b,ray.move(seed.word,i*m.g));
        b=join(b,ray.move(entry,left*m.g));
        // The last few packets and the core may interact arbitrarily.
        // Simulate them jointly until the exact original core returns.
        for(int j=0;j<32768/m.p;++j) {
            Track a;
            b=evolve(b,m.p,&a);
            need(ray.separation(a,ship)<=(tick+j)*m.w);
            tail.insert(tail.end(),std::make_move_iterator(a.begin()),std::make_move_iterator(a.end()));
            if(b==seed.core) { m.close=j+1; break; }
        }
        need(m.close>0);
        // In later rounds n grows by extra packets, so inserting extra/loss
        // more loop trips must preserve the phase at the start of the tail.
        m.firstTicks=tick+m.close;
        I d=m.g-m.w;
        need((m.firstTicks*m.w)%d==0);
        m.extra=m.firstTicks*m.w/d;
        need(m.extra%m.loss==0);
        I dt=m.extra+(m.extra/m.loss)*m.loop;
        need(dt%m.phases==0 && dt%m.firstTicks==0);
        m.factor=1+dt/m.firstTicks;
        need(m.factor>=2);
    }

    void commit(Data& d,std::size_t budget) const {
        std::size_t cost=sizeof(Program)+m.cut.size()*sizeof(int);
        std::vector<Group> groups(4);
        auto save=[&](int id,const Track& t) {
            auto& phases=groups[id].phase;
            for(const auto& b:t) {
                phases.emplace_back(b);
                cost+=phases.back().bytes();
                need(cost<=budget-d.bytes);
            }
        };
        groups[0].phase.reserve(core.size()); groups[1].phase.reserve(ship.size());
        groups[2].phase.reserve(path.size()*m.p); groups[3].phase.reserve(tail.size());
        save(0,core); save(1,ship);
        for(auto& edge:path) save(2,edge.frames);
        save(3,tail);
        std::vector<std::vector<Pt>> stream;
        stream.reserve(m.p);
        for(const auto& b:word) {
            stream.push_back(unpack(b));
            cost+=sizeof(std::vector<Pt>)+stream.back().capacity()*sizeof(Pt);
        }
        need(cost<=budget-d.bytes);
        d.stream=std::move(stream); d.drift=ray.vec(m.g);
        d.program=std::make_shared<Program>(m);
        d.groups=std::move(groups); d.bytes+=cost;
        d.reason="certified_geometric";
    }
};

struct Certificate {
    int base=0,boundary=0,p=0,phases=0,split=0,lead=0,loop=0;
    Ray ray{};
    std::string equation;
    explicit Certificate(std::istream& in,std::string tag={}) {
        std::string rest;
        if(tag.empty()) need(bool(in>>tag));
        need(bool(in>>base>>ray.e.x>>ray.e.y>>boundary>>p>>phases>>split>>lead>>loop));
        need(tag=="SCG1" && base>=0 && base<=10000000);
        need(std::find(std::begin(axes),std::end(axes),ray.e)!=std::end(axes));
        need(p>0 && p<=1024 && phases>0 && phases<=1024/p);
        std::getline(in,rest);
        need(rest.empty() || rest=="\r");
        need(bool(std::getline(in,equation)));
        if(!equation.empty() && equation.back()=='\r') equation.pop_back();
        need(!(in>>rest));
    }
    void check(const Board& b,Data& d,std::size_t budget) const {
        need(population(b)<=4096);
        std::vector<Pt> near,far;
        for(auto x:unpack(b)) (dot(x,ray.e)<boundary?near:far).push_back(x);
        need(!near.empty() && !far.empty());
        Board c=pack(near);
        auto extra=unpack(minus(evolve(c,p*phases),c));
        need(!extra.empty() && extra.size()%phases==0);
        std::sort(extra.begin(),extra.end(),[&](Pt x,Pt y){return dot(x,ray.e)<dot(y,ray.e);});
        extra.resize(extra.size()/phases);
        Seed seed{ray,c,pack(far),pack(extra),p,phases};
        Builder builder(seed);
        builder.primitives(b);
        builder.replayPath(split,lead,loop);
        builder.verify();
        need(builder.m.boundary==boundary && builder.m.describe(base)==equation);
        builder.commit(d,budget);
    }
};

// Search is deliberately incomplete. Projections, cut positions and all
// time bounds below only generate candidates, never justify a transition.
inline bool trySplit(const Board& b,Ray ray,int cut,Data& data,std::size_t budget) {
    std::vector<Pt> near,far;
    for(auto p:unpack(b)) (dot(p,ray.e)<cut?near:far).push_back(p);
    Board c=pack(near),s=pack(far),moving=s;
    Stepper st;
    int sp=0;
    for(int i=1;i<=64;++i) {
        st.step(moving);
        if(moving.empty()) return false;
        if(population(moving)!=I(far.size())) continue;
        try {
            int v=ray.scalar(translation(s,moving));
            if(v<=0) return false;
            sp=i; break;
        } catch(Reject&) {}
    }
    if(!sp) return false;
    Board end=c;
    for(int t=1;t<=1024;++t) {
        st.step(end);
        if(t%sp || population(end)<=I(near.size()) || !contains(end,c)) continue;
        auto extra=unpack(minus(end,c));
        std::sort(extra.begin(),extra.end(),[&](Pt x,Pt y){return dot(x,ray.e)<dot(y,ray.e);});
        for(int p=sp;p<=t;p+=sp) {
            if(t%p || extra.size()%(t/p)) continue;
            Seed seed{ray,c,s,pack({extra.begin(),extra.begin()+extra.size()/(t/p)}),p,t/p};
            try {
                Builder builder(seed);
                builder.primitives(b);
                builder.infer();
                builder.verify();
                builder.commit(data,budget);
                return true;
            } catch(Reject&) {}
        }
        // A strict superset can also be a different core phase with extra
        // cells. Keep looking until the emitter itself has closed.
    }
    return false;
}
inline bool discover(const Board& b,Data& data,std::size_t budget) {
    if(population(b)>4096 || b.empty() || budget-data.bytes<4096) return false;
    auto live=unpack(b);
    std::vector<int> z(live.size());
    for(Pt dir:axes) {
        for(std::size_t j=0;j<z.size();++j) z[j]=dot(live[j],dir);
        std::sort(z.begin(),z.end());
        int best=0,cut=0;
        for(std::size_t j=1;j<z.size();++j) {
            int gap=z[j]-z[j-1];
            if(gap>best) { best=gap; cut=z[j]; }
        }
        if(best>=16*dot(dir,dir) && trySplit(b,{dir},cut,data,budget)) return true;
    }
    return false;
}
} // namespace recurrence
