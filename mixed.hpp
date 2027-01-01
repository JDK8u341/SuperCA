// Included in namespace life64. Compose two independently certified orbits.
// A proposal partitions generation zero only. Acceptance requires a gap
// wider than two Moore radii in every phase, including both transients.
#pragma once
namespace mixed {
using regions::project;
using recurrence::need;
using Part=std::shared_ptr<const Data>;
constexpr I cap=1000000000000LL;
struct Program {
    Pt normal;
    I level;
    Part high,low;
    static void part(std::ostream& out,const Data& d) {
        if(d.area) d.area->writeChart(out,d.stop);
        else d.program->write(out,d.stop);
    }
    void write(std::ostream& out) const {
        out<<"SCU14 "<<normal.x<<" "<<normal.y<<" "<<level<<"\n";
        part(out,*high);
        out<<"AND\n";
        part(out,*low);
    }
    std::string describe() const {
        std::ostringstream out;
        out<<"independent normal=("<<normal.x<<","<<normal.y<<") level="<<level;
        for(const auto& d:{high,low})
            out<<"\n"<<(d->area?d->area->describe(d->stop):d->program->describe(d->stop));
        return out.str();
    }
};

inline Pt neg(Pt h) {return {-h.x,-h.y};}
inline I width(Pt h) {return I(std::abs(h.x))+std::abs(h.y);}
inline bool supported(const Data& d) {
    return d.program || (d.area && !d.area->meeting && d.area->layers.empty() &&
                         d.area->more.empty() && d.area->walls.empty());
}

inline Wide highest(const Plane& a,Pt h) {
    // For each word only one of its two extreme occupied bits matters.
    Wide best=std::numeric_limits<Wide>::min();
    for(auto w:a.words) {
        I x=((w.k&(stride-1))-bias)*64+(h.x<0?std::countr_zero(w.bits):63-std::countl_zero(w.bits));
        best=std::max(best,Wide(x)*h.x+Wide(w.k>>32)*h.y);
    }
    return best;
}

// Upper support in direction h. If a face or stream can advance towards
// the fence, decline this proof, even when the first snapshots look safe.
inline std::optional<Wide> ceiling(const Data& d,Pt h) {
    Wide top=std::numeric_limits<Wide>::min();
    if(d.area) {
        if(d.area->topRate(h)>0) return {};
        for(const auto& f:d.area->phase) for(const auto& k:f.live) {
            auto t=regions::expand(d.area->c,k,0);
            Wide v=t.origin.x*h.x+t.origin.y*h.y;
            if(t.dim) v+=t.last*std::max({I(0),project(t.a,h),project(t.b,h)});
            top=std::max(top,v);
        }
    } else {
        const auto& m=*d.program;
        const auto velocity=project(m.axis,h);
        if(velocity>0) return {};
        for(const auto& word:d.stream) for(auto q:word) top=std::max(top,Wide(project(q,h)));
        for(const auto& group:d.groups)
            for(const auto& f:group.phase) top=std::max(top,highest(f,h));
        // The independent Lean reconstruction keeps an already detached
        // ship inside the leading template until the repeating strip.
        for(int i=m.split;i<m.lead;++i) {
            Wide v=((Wide(m.rise)+i)*m.w-(Wide(m.rise)+m.cut[i])*m.g)*velocity;
            for(const auto& a:d.groups[1].phase)
                if(a.count) top=std::max(top,highest(a,h)+v);
        }
    }
    for(const auto& a:d.prefix) top=std::max(top,highest(a,h));
    if(top==std::numeric_limits<Wide>::min()) return {};
    return top;
}

// Conservative bound for the signed 128-bit fast path. Longer times use Big.
inline Wide peak(const Data& d) {
    Wide n=0;
    for(const auto& a:d.prefix) n=std::max(n,Wide(a.count));
    if(d.area) {
        for(int r=0;r<d.area->p;++r)
            n=std::max(n,d.area->phase[r].count.eval((Wide(UINT64_MAX)-d.stop-r)/d.area->p));
    } else {
        Wide cells=0,word=0;
        for(const auto& g:d.groups) {
            Wide most=0;
            for(const auto& a:g.phase) most=std::max(most,Wide(a.count));
            cells+=most;
        }
        for(const auto& a:d.stream) word=std::max(word,Wide(a.size()));
        n=std::max(n,cells+word*UINT64_MAX);
    }
    return n;
}

inline Part assemble(Part a,Part b,Pt h,std::optional<I> proposed,std::size_t budget) {
    if(!supported(*a) || !supported(*b) || !regions::inside(h,2048) || h==Pt{}) return {};
    if(a->bytes>budget || b->bytes>budget-a->bytes ||
       sizeof(Program)>budget-a->bytes-b->bytes) return {};
    auto u=ceiling(*a,neg(h)),v=ceiling(*b,h);
    if(!u || !v) return {};
    Wide left=*v+2*width(h)+1,right=-*u;
    Wide level=proposed?Wide(*proposed):left+(right-left)/2;
    if(level<left || level>right || level< -cap || level>cap) return {};
    if(peak(*a)>std::numeric_limits<Wide>::max()-peak(*b)) return {};
    auto d=std::make_shared<Data>();
    d->reason="certified_union";
    d->stop=std::max(a->stop,b->stop);
    d->bytes=a->bytes+b->bytes+sizeof(Program);
    d->mixed=std::make_shared<Program>(Program{h,I(level),a,b});
    return d;
}

struct Certificate {
    Pt h{};
    I level=0;
    std::string a,b;
    explicit Certificate(std::istream& in) {
        std::string s,extra;
        need(bool(std::getline(in,s)));
        std::istringstream line(s);
        need(bool(line>>h.x>>h.y>>level) && !(line>>extra));
        need(regions::inside(h,2048) && h!=Pt{} && -cap<=level && level<=cap);
        bool second=false;
        while(std::getline(in,s)) {
            if(!s.empty() && s.back()=='\r') s.pop_back();
            if(s=="AND") {need(!second);second=true;continue;}
            auto& dst=second?b:a;
            need(dst.size()+s.size()<524288);
            dst+=s;
            dst+='\n';
        }
        for(const auto& part:{&a,&b}) {
            std::istringstream stream(*part);
            std::string tag;
            need(bool(stream>>tag) && (tag=="SCR2" || tag=="SCG1"));
        }
    }
};
// Candidate cuts come only from gaps in observed projections. Nearby
// normals often induce the same partition, so compile each split just once.
// A missed cut never affects the fallback single-program compiler.
struct Proposal {
    Pt normal;
    I level,gap;
};
inline std::vector<Proposal> proposals(const Board& b) {
    const I n=population(b);
    if(n<40 || n>131072) return {};
    if(!b.empty() && (b.back().k>>32)-(b.front().k>>32)<80) {
        int x=4096;
        for(auto a:b) x=std::min(x,int((a.k-bias)&(stride-1))*64+std::countr_zero(a.bits));
        bool wide=false;
        for(auto a:b) if(int((a.k-bias)&(stride-1))*64+63-std::countl_zero(a.bits)>=x+80) {
            wide=true;
            break;
        }
        if(!wide) return {};
    }
    std::vector<Proposal> choices;
    auto points=unpack(b);
    for(auto h:std::array<Pt,8>{{{1,0},{0,1},{1,1},{1,-1},{1,2},{1,-2},{2,1},{2,-1}}}) {
        std::vector<int> counts(std::size_t(4096*width(h)+1));
        I bias0=4095*(std::max(0,-h.x)+std::max(0,-h.y));
        for(Pt p:points) ++counts[std::size_t(project(p,h)+bias0)];
        I prev=0,total=0;
        for(I i=0;i<I(counts.size());++i) if(counts[i]) {
            const I gap=(i-prev)/width(h);
            const I smaller=std::min(total,n-total);
            if(gap>=16 && smaller>=20 && smaller<=4096)
                choices.push_back({h,i-bias0,gap});
            prev=i;
            total+=counts[i];
        }
    }
    std::stable_sort(choices.begin(),choices.end(),[](auto a,auto b){return a.gap>b.gap;});
    return choices;
}

template<class Compile> inline Part discover(const Board& b,int limit,std::size_t budget,Compile compile) {
    if(limit<64 || budget<sizeof(Program)) return {};
    std::vector<Board> seen;
    auto choices=proposals(b);
    for(auto a:choices) {
        auto [hi,lo]=regions::split(b,{a.normal,a.level,{}});
        bool flip=population(hi)>population(lo);
        if(flip) std::swap(hi,lo);
        if(std::find(seen.begin(),seen.end(),hi)!=seen.end()) continue;
        seen.push_back(hi);
        if(seen.size()>3) break;
        try {
            auto left=budget-sizeof(Program);
            auto u=compile(hi,std::min(limit,8192),left);
            if(!supported(*u) || u->bytes>=left) continue;
            auto v=compile(lo,std::min(limit,8192),left-u->bytes);
            if(!supported(*v)) continue;
            // Prefer the existing synchronized mosaic for matching charts.
            if(u->area && v->area && u->area->p==v->area->p && u->stop==v->stop) continue;
            for(auto c:choices) {
                const regions::Cut cut{c.normal,c.level,{}};
                // Check equality of the two input partitions, not only sizes.
                auto q=regions::split(b,cut);
                if(q.first==hi) {
                    if(auto d=assemble(u,v,c.normal,{},budget)) return d;
                } else if(q.second==hi) {
                    if(auto d=assemble(v,u,c.normal,{},budget)) return d;
                }
            }
        } catch(const std::length_error&) {
            // The two parts did not fit. The ordinary compiler may still fit.
        }
    }
    return {};
}
} // namespace mixed
