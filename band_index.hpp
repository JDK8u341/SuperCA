// Compact exact prefix and phase checkpoints for long periods.
#pragma once
namespace bands {
struct Journal {
    int spacing=1;
    std::vector<Board> pages;
    std::vector<I> counts;
    std::size_t payload=0;
    std::size_t bytes() const {
        return sizeof(Journal)+payload+pages.capacity()*sizeof(Board)+counts.capacity()*sizeof(I);
    }
    void compact() {
        std::vector<Board> keep;
        keep.reserve((pages.size()+1)/2);
        payload=0;
        for(std::size_t i=0;i<pages.size();i+=2) {
            keep.push_back(std::move(pages[i]));
            payload+=keep.back().capacity()*sizeof(Word);
        }
        pages.swap(keep);
        spacing*=2;
    }
    void fit(std::size_t budget) {
        while(bytes()>budget && spacing<4096 && pages.size()>1) compact();
        need(bytes()<=budget);
    }
    void append(const Board& b,std::size_t budget) {
        if(counts.size()%spacing==0) {
            pages.push_back(b);
            payload+=pages.back().capacity()*sizeof(Word);
        }
        counts.push_back(population(b));
        fit(budget);
    }
    Board restore(int t) const {
        need(t>=0 && t<int(counts.size()));
        Board b=pages[t/spacing];
        Stepper sim;
        for(int j=t%spacing;j;--j) sim.step(b);
        return b;
    }
    void truncate(int t) {
        need(t>=0 && t<=int(counts.size()));
        counts.resize(t);
        counts.shrink_to_fit();
        while(pages.size()>std::size_t((t+spacing-1)/spacing)) {
            payload-=pages.back().capacity()*sizeof(Word);
            pages.pop_back();
        }
        pages.shrink_to_fit();
    }
};

inline std::size_t cost(const Model& m) {
    return (m.left.gaps.capacity()+m.right.gaps.capacity()+m.vertical.gaps.capacity())*sizeof(Gap);
}

struct Program {
    Journal history;
    int base=0,p=0;
    Model m;
    std::vector<Polynomial> weights;
    int refinements=0;
    std::size_t overhead() const {
        return sizeof(Program)-sizeof(Journal)+cost(m)+weights.capacity()*sizeof(Polynomial);
    }
    std::size_t bytes() const {return overhead()+history.bytes();}
    std::string describe() const {
        std::ostringstream s;
        s<<"bands base="<<base<<" period="<<p<<" u=("<<m.grid.u.x<<","<<m.grid.u.y
          <<") v=("<<m.grid.v.x<<","<<m.grid.v.y<<") advance="<<m.advance<<" cut="<<m.cut
          <<" insertions="<<m.left.gaps.size()<<"/"<<m.right.gaps.size()<<"/"<<m.vertical.gaps.size()
          <<" stride="<<history.spacing<<" refinements="<<refinements;
        if(m.fork.active()) s<<" hinge="<<m.fork.hinge<<" split="<<m.fork.split<<" slope="<<m.fork.slope;
        if(m.bend.active()) s<<" axis=("<<m.bend.axis.x<<","<<m.bend.axis.y<<") seam="<<m.bend.seam;
        if(p) {
            const auto& g=weights.front();
            s<<" phase0="<<decimal(g.base)<<"+"<<decimal(g.first)<<"*n+"
             <<decimal(g.second)<<"*binom(n,2)";
        }
        return s.str();
    }
    void write(std::ostream& out) const {
        need(p!=0);
        if(m.fork.active()) out<<"SCF6 "<<m.fork.hinge<<" "<<m.fork.split<<" "<<m.fork.slope<<"\n";
        if(m.bend.active()) out<<"SCW5 "<<m.bend.axis.x<<" "<<m.bend.axis.y<<" "<<m.bend.seam<<"\n";
        out<<"SCB3 "<<base<<" "<<p<<" "<<m.grid.u.x<<" "<<m.grid.u.y<<" "
           <<m.grid.v.x<<" "<<m.grid.v.y<<" "<<m.advance<<" "<<m.cut<<"\n";
        for(auto r:{&m.left,&m.right,&m.vertical}) {
            out<<r->fixed<<" "<<r->gaps.size();
            for(auto& g:r->gaps) out<<" "<<g.lo<<" "<<g.hi<<" "<<g.cut<<" "<<g.extra;
            out<<"\n";
        }
        for(const auto& a:weights)
            out<<decimal(a.base)<<" "<<decimal(a.first)<<" "<<decimal(a.second)<<"\n";
    }
    template<class Z,class Emit> void eachTerm(const Board& b,Z n,Emit&& emit) const {
        scan(b,[&](Pt k){
            auto [i,j]=m.tile(k);
            Source s;
            if(m.source(i,j,s)) m.terms(k,s,n,emit);
        });
    }
    template<class Z> void dump(std::ostream& out,const Board& b,Z n,Z pop) const {
        std::size_t count=0;
        eachTerm(b,n,[&](const TermOf<Z>&){++count;});
        out<<"LIFE64 2 "<<count<<" "<<decimal(pop)<<"\n";
        eachTerm(b,n,[&](const TermOf<Z>& a){
            out<<"TILE "<<a.dim<<" "<<decimal(a.origin.x)<<" "<<decimal(a.origin.y)<<" "
               <<a.a.x<<" "<<a.a.y<<" "<<a.b.x<<" "<<a.b.y<<" "<<decimal(a.last)<<"\n";
        });
    }
};

// Replay and search share the same acceptance test. An observation at
// the last phase is NOT a substitute for checking the intervening phases.
inline std::vector<Polynomial> validateCycle(const Board& start,const Model& m,int base,int p,
                                              int& failing,Journal* save=nullptr,std::size_t budget=0) {
    std::vector<Polynomial> weights;
    weights.reserve(p);
    auto b=start;
    Stepper sim;
    for(failing=0;failing<p;++failing) {
        if(save) save->append(b,budget);
        auto w=learn(m,b);
        need(w.fits((Wide(UINT64_MAX)-base-failing)/p));
        weights.push_back(w);
        sim.step(b);
    }
    match(m,start,b,weights[0]);
    return weights;
}

inline std::shared_ptr<Program> read(Board b,std::istream& in,int limit,std::size_t budget,const std::string& format="SCB3") {
    auto prog=std::make_shared<Program>();
    auto& m=prog->m;
    if(format=="SCF6") {
        std::string tag;
        need(bool(in>>m.fork.hinge>>m.fork.split>>m.fork.slope>>tag) && tag=="SCB3" && m.fork.active());
    }
    if(format=="SCW5") {
        std::string tag;
        need(bool(in>>m.bend.axis.x>>m.bend.axis.y>>m.bend.seam>>tag) && tag=="SCB3");
        m.bend.validate();
    }
    need(bool(in>>prog->base>>prog->p>>m.grid.u.x>>m.grid.u.y>>m.grid.v.x>>m.grid.v.y
           >>m.advance>>m.cut));
    need(0<=prog->base && prog->base<=limit && prog->base<=10000000);
    for(auto r:{&m.left,&m.right,&m.vertical}) {
        int count=0;
        need(bool(in>>r->fixed>>count) && 0<=count && count<=maxCuts);
        r->gaps.resize(count);
        for(auto& g:r->gaps) need(bool(in>>g.lo>>g.hi>>g.cut>>g.extra));
    }
    m.validate(prog->p);
    std::size_t extra=prog->overhead()+prog->p*sizeof(Polynomial);
    need(extra<=budget);
    Stepper sim;
    for(int t=0;t<prog->base;++t) {
        prog->history.append(b,budget-extra);
        sim.step(b);
    }
    int phase=0;
    prog->weights=validateCycle(b,m,prog->base,prog->p,phase,&prog->history,budget-extra);
    for(const auto& a:prog->weights) {
        std::string x,y,z;
        need(bool(in>>x>>y>>z));
        need(x==decimal(a.base) && y==decimal(a.first) && z==decimal(a.second));
    }
    std::string trailing;
    need(!(in>>trailing) && prog->bytes()<=budget);
    return prog;
}

// Frames own this lazy cache. Population queries need no reconstruction.
// A point or dump advances only t mod spacing or (base+r) mod spacing
// steps from a saved page, independently of the jump distance.
struct Lazy {
    std::once_flag once;
    std::unique_ptr<Plane> result;
    const Plane& get(const Journal& h,int t) {
        std::call_once(once,[&]() {result=std::make_unique<Plane>(h.restore(t));});
        return *result;
    }
};
} // namespace bands
