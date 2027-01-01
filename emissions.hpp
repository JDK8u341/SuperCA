#pragma once
// Additional certificate for a fixed emitter with several escaping streams.
// The partition is inferred from the new cells after P generations.
namespace emissions {
using namespace recurrence;
inline std::vector<Board> clusters(const Board& e) {
    auto ps=unpack(e);
    std::vector<Board> out;
    while(!ps.empty()) {
        std::vector<Pt> component{ps.back()}; ps.pop_back();
        for(std::size_t i=0;i<component.size();++i)
            for(std::size_t j=0;j<ps.size();) {
                Pt v=ps[j]-component[i];
                if(std::abs(v.x)<=2 && std::abs(v.y)<=2) {
                    component.push_back(ps[j]);
                    ps[j]=ps.back(); ps.pop_back();
                } else ++j;
            }
        out.push_back(pack(std::move(component)));
    }
    return out;
}
// A sufficient separating axis for two independently chosen copy indices.
inline bool diverge(Pt diff,Pt v,Pt w) {
    for(Pt axis:axes)
        if(dot(diff,axis)>2*dot(axis,axis) && dot(v,axis)>=0 && dot(w,axis)<=0)
            return true;
    return false;
}
inline void prove(const Board& b,const Board& end,int p,Data& d,std::size_t budget) {
    auto e=minus(end,b);
    std::map<std::pair<int,int>,Board> parts;
    for(const auto& c:clusters(e)) {
        Pt v=translation(c,evolve(c,p));
        need(v!=Pt{});
        auto& group=parts[{v.x,v.y}];
        group=join(group,c);
    }
    // Same velocities may interact inside one batch. Recheck each whole
    // batch and compare all phases, including any population fluctuations.
    std::size_t bytes=0;
    std::vector<Train> trains;
    for(const auto& [offset,c]:parts) {
        Pt v{offset.first,offset.second};
        Track a;
        need(evolve(c,p,&a)==shift(c,v));
        Train tr{v,{}};
        tr.phases.reserve(p);
        for(int i=0;i<p;++i) {
            auto points=unpack(a[i]);
            need(!points.empty() && points.size()<=512);
            for(Pt x:points) {
                for(Pt y:points) need(!intersects(x-y+v,v,2));
                for(const auto& prev:trains)
                    for(Pt y:prev.phases[i]) need(diverge(x-y,v,prev.delta));
            }
            bytes+=sizeof(points)+points.capacity()*sizeof(Pt);
            tr.phases.push_back(std::move(points));
        }
        trains.push_back(std::move(tr));
    }
    Group core{};
    core.phase.reserve(p);
    auto state=b;
    Stepper sim;
    for(int i=0;i<p;++i) {
        for(auto x:unpack(state))
            for(const auto& tr:trains)
                for(Pt y:tr.phases[i]) need(!intersects(y-x,tr.delta,2));
        core.phase.emplace_back(state);
        bytes+=core.phase.back().bytes();
        need(bytes<=budget-d.bytes);
        sim.step(state);
    }
    need(state==end);
    d.groups.push_back(std::move(core));
    d.trains=std::move(trains);
    d.period=p; d.bytes+=bytes;
    d.reason="certified_streams";
}
inline bool discover(const Board& b,Data& d,std::size_t budget) {
    if(b.empty() || population(b)>4096 || budget-d.bytes<4096) return false;
    Board end=b;
    Stepper sim;
    I initial=population(b);
    int attempts=0;
    for(int p=1;p<=512;++p) {
        sim.step(end);
        I n=population(end);
        if(n==initial && end!=b) {
            // A translating whole pattern may have any integral displacement.
            try {
                Pt v=translation(b,end);
                Group g{v,{}};
                g.phase.reserve(p);
                std::size_t bytes=0;
                Board state=b;
                for(int i=0;i<p;++i) {
                    g.phase.emplace_back(state);
                    bytes+=g.phase.back().bytes();
                    need(bytes<=budget-d.bytes);
                    sim.step(state);
                }
                d.groups.push_back(std::move(g));
                d.period=p; d.bytes+=bytes; d.reason="certified_translation";
                return true;
            } catch(Reject&) {}
        }
        if(n<=initial || n-initial>512 || !contains(end,b)) continue;
        if(++attempts>16) break;
        try { prove(b,end,p,d,budget); return true; }
        catch(Reject&) {}
    }
    return false;
}
} // namespace emissions
