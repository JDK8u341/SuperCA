// Infer translating components even if their convex hull projections
// overlap the expanding core. All decisions here are proposals only.
#pragma once
struct Flight {
    Board cells;
    Pt delta,lo,hi,phaseLo,phaseHi;
};

inline std::vector<Flight> flights(const Board& x,const Board& y,int p,int radius) {
    auto pts=unpack(x);
    Board available=x;
    auto take=[&](Pt q) {
        auto i=std::lower_bound(available.begin(),available.end(),key(q),
            [](Word a,I k){return a.k<k;});
        if(i==available.end() || i->k!=key(q) || !(i->bits&mask(q))) return false;
        i->bits^=mask(q);
        return true;
    };
    struct Component {
        std::vector<Pt> cells;
        Pt low,high;
        int gap=INT32_MAX;
    };
    std::vector<Component> groups;
    for(auto root:pts) {
        if(!take(root)) continue;
        std::vector<Pt> group{root};
        for(std::size_t i=0;i<group.size();++i) {
            Pt q=group[i];
            for(int dx=-radius;dx<=radius;++dx) for(int dy=-radius;dy<=radius;++dy) {
                Pt u=q+Pt{dx,dy};
                if(take(u)) group.push_back(u);
            }
        }
        if(group.size()<3 || group.size()>512 || group.size()*2>=pts.size()) continue;
        Pt lo=root,hi=root;
        for(auto q:group) {
            lo={std::min(lo.x,q.x),std::min(lo.y,q.y)};
            hi={std::max(hi.x,q.x),std::max(hi.y,q.y)};
        }
        groups.push_back({std::move(group),lo,hi});
    }
    // A prolific emitter can supply thousands of apparent ships before
    // the first isolated one in scan order. Rank by distance to the nearest
    // point outside the component box before applying the proposal budget.
    if(groups.size()>32) {
        for(auto& g:groups) for(auto q:pts) {
            int d=std::max({g.low.x-q.x,q.x-g.high.x,g.low.y-q.y,q.y-g.high.y});
            if(d<=0) continue;
            g.gap=std::min(g.gap,d);
            if(d==1) break;
        }
        std::stable_sort(groups.begin(),groups.end(),[](const auto& l,const auto& r){
            return l.gap>r.gap;
        });
    }
    int tries=0;
    std::vector<Flight> out;
    for(const auto& g:groups) {
        if(++tries>96 || out.size()>=32) break;
        try {
            Board b=pack(g.cells);
            recurrence::Track track;
            auto moved=recurrence::evolve(b,p,&track);
            Pt velocity=recurrence::translation(b,moved);
            if(!inside(velocity,p) || !recurrence::contains(y,moved)) continue;
            Pt lo=g.low,hi=g.high;
            auto extend=[&](Pt q) {
                lo={std::min(lo.x,q.x),std::min(lo.y,q.y)};
                hi={std::max(hi.x,q.x),std::max(hi.y,q.y)};
            };
            Path initial{lo,hi};
            if(std::count_if(pts.begin(),pts.end(),[&](Pt q){return initial.selects(q);})
                  !=std::ptrdiff_t(g.cells.size())) continue;
            for(auto& z:track) for(Pt q:unpack(z)) extend(q);
            out.push_back({std::move(b),velocity,initial.low,initial.high,lo-Pt{2,2},hi+Pt{2,2}});
        } catch(const Reject&) {}
    }
    std::stable_sort(out.begin(),out.end(),[](const Flight& a,const Flight& b){
        return l1(a.delta)>l1(b.delta);
    });
    return out;
}

// Minimal positive cycle stride yielding an integral lattice displacement.
// Derive how many early cycles to test separately before every translated
// neighborhood is in a single clipped sector for each residue.
inline Cut planFlight(const Chart& c,const Flight& f) {
    Pt delta=f.delta-c.drift;
    I u=det(delta,c.v),v=det(c.u,delta);
    I g=std::gcd(std::gcd(u,v),c.d);
    I stride=c.d/g;
    need(0<stride && stride<=256);
    I lead=0;
    auto bound=[&](I start,I speed,int cap) {
        if(!speed) return;
        I target=cap*c.d+(speed<0?start+1:-start);
        if(target>0) lead=std::max(lead,(target-1)/std::abs(speed)+1);
    };
    for(int x:{f.phaseLo.x,f.phaseHi.x}) for(int y:{f.phaseLo.y,f.phaseHi.y}) {
        Pt z=Pt{x,y}-c.origin;
        bound(det(z,c.v),u,c.hx);
        bound(det(c.u,z),v,c.hy);
    }
    need(lead<=2048);
    Path path{f.lo,f.hi,{int(u/g),int(v/g)},int(stride),int(lead)};
    path.validate(c,f.delta);
    return {{},0,f.delta,path};
}

// A root envelope can move much faster than the lattice origin. If a
// proposed ship also occurs at generation zero, strip its phase there
// and try the initial envelope of the remainder. This affects proposals
// only: certify() always checks the actual checkpoint and every phase.
inline std::optional<Pt> earlierCenter(const Board& initial,const std::vector<Flight>& parts,
                                       std::size_t first,std::size_t count,int p,int t) {
    if(!t || initial.empty()) return {};
    const int phase=(p-t%p)%p,cycles=(t+phase)/p;
    Board body=initial;
    for(std::size_t i=0;i<count;++i) {
        const auto& f=parts[first+i];
        auto start=recurrence::shift(recurrence::evolve(f.cells,phase),scale(f.delta,-cycles));
        if(start.empty() || !recurrence::contains(body,start)) return {};
        body=recurrence::minus(body,start);
    }
    if(body.empty()) return {};
    return center(body);
}

#include "encounter_search.hpp"

inline std::shared_ptr<Program> tryFlights(const Board& initial,const Board& a,const Board& next,int p,int t,
                                           std::size_t budget,int radius) {
    auto parts=flights(a,next,p,radius);
    if(parts.empty()) return {};
    auto fit=[&](std::size_t n,std::size_t first=0)->std::shared_ptr<Program> {
        try {
            Board x=a,y=next;
            for(std::size_t i=0;i<n;++i) {
                auto& f=parts[first+i];
                x=recurrence::minus(x,f.cells);
                y=recurrence::minus(y,recurrence::shift(f.cells,f.delta));
            }
            if(x.empty() || y.empty()) return {};
            const auto models=candidates(x,y,p);
            if(models.empty()) return {};
            const auto current=center(x);
            for(bool earlier:{false,true}) {
                const auto past=earlier ? earlierCenter(initial,parts,first,n,p,t) : std::optional<Pt>{};
                if(earlier && !past) break;
                // Sign changes on a lattice axis change which side owns the
                // boundary under floor division. Preserve positive determinant.
                for(int turn=0;turn<4;++turn) for(auto model:models) try {
                    for(int j=0;j<turn;++j) {
                        std::swap(model.u,model.v);
                        model.v=Pt{}-model.v;
                    }
                    Pt o=earlier ? *past+scale(model.drift,t/p) : current;
                    if(earlier && o==current) continue;
                    Chart c{o,model.u,model.v,model.drift};
                    c.validate(p);
                    Board l=x,r=y;
                    Stepper simL,simR;
                    for(int i=0;i<p;++i) {
                        need(inferCaps(c,l,r));
                        simL.step(l);simR.step(r);
                    }
                    try {
                        std::vector<Cut> cs;
                        for(std::size_t i=0;i<n;++i) cs.push_back(planFlight(c,parts[first+i]));
                        try {return certify(a,c,p,t,budget,cs);}
                        catch(const Reject&) {
                            for(auto& cut:cs) cut.path->contact=true;
                            return certify(a,c,p,t,budget,cs);
                        }
                    } catch(const Reject&) {
                        if(n==2) {
                            auto w=tryMeeting(a,x,c,parts[first],parts[first+1],p,t,budget);
                            if(w) return w;
                        }
                    }
                } catch(const Reject&) {}
            }
        } catch(const Reject&) {}
        return {};
    };
    if(auto w=fit(parts.size())) return w;
    for(std::size_t n=1;n<parts.size() && n<=8;++n)
        if(auto w=fit(n)) return w;
    // Components of the core may themselves translate for a period.
    // Do not force a faster component to be peeled before a slower one.
    for(std::size_t i=1;i<parts.size();++i)
        if(auto w=fit(1,i)) return w;
    return {};
}

inline std::shared_ptr<Program> paths(const Board& initial,const Board& a,const Board& next,int p,int t,
                                      std::size_t budget) {
    if(p>512 || population(a)>24000 || population(next)>42000) return {};
    if(auto w=tryFlights(initial,a,next,p,t,budget,2)) return w;
    return tryFlights(initial,a,next,p,t,budget,1);
}
