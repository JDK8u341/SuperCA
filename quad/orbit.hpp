// A time index on canonical whole planes. Only repeated *complete*
// states permit reduction of an unbounded target modulo a period.
#pragma once
#include "jump.hpp"
#include "tune.hpp"
#include <optional>
#include <ostream>
#include <type_traits>

namespace life64 {
using Wide=__int128_t;
using I=std::int64_t;
using U=std::uint64_t;
#include "../big.hpp"
}

namespace superca::quad {
using life64::Big;

// Fixed center and at most 63 levels of 32-bit identities. Before a
// repeated state the sum of all automatic step lengths is < 2^101.
// Only these materialized times use Count. Targets are arbitrary Bigs.
inline Count residue(const Big& t,Count n) {
    if(!n || n>=(Count(1)<<101) || t<0) throw std::logic_error("invalid orbit period");
    if(n<=INT64_MAX) return Count(t%Coord(n));
    Count acc=0;
    for(char ch:decimal(t)) acc=(acc*10+unsigned(ch-'0'))%n;
    return acc;
}
struct Snapshot {
    Count time;
    Frame frame;
};
struct Answer {
    Frame frame;
    std::size_t base;
    Bits remainder;
    Count time;
    bool skipped;
};

class Orbit {
    std::unordered_map<Bits,std::size_t> seen;
    void remember(Count t,Frame f) {
        f=engine.reduce(f);
        auto [it,fresh]=seen.emplace((Bits(f.d)<<32)|f.id,history.size());
        if(!fresh) {
            if(history[it->second].frame!=f) throw std::logic_error("center invariant");
            cycle=it->second;
        }
        history.push_back({t,f});
    }
public:
    Jump engine;
    Frame initial;
    std::vector<Snapshot> history;
    std::optional<std::size_t> cycle;

    Orbit(const Cells& input,Plan schedule,std::size_t bytes):
        engine(schedule.tile,schedule.step,bytes),
        initial(Import(engine.pool,input).read()) {remember(0,initial);}
    Count onset() const {return history.at(cycle.value()).time;}
    Count period() const {return history.back().time-onset();}
    Answer query(const Big& target) {
        if(target<0) throw std::invalid_argument("negative generation");
        while(!cycle) {
            auto [t,f]=history.back();
            Bits dt=engine.capacity(f.d+1);
            if(target<Big(t+dt)) break;
            remember(t+dt,engine.advance(f,dt));
        }
        bool skip=cycle && target>=Big(history.back().time);
        Big t=skip ? Big(onset()+residue(target-Big(onset()),period())) : target;
        auto it=std::upper_bound(history.begin(),history.end(),t,
            [](const Big& v,const Snapshot& s){return v<Big(s.time);})-1;
        Bits tail=Bits(t-Big(it->time));
        Frame f=it->frame;
        if(tail) f=engine.reduce(engine.advance(f,tail));
        return {f,std::size_t(it-history.begin()),tail,it->time+tail,skip};
    }
};
} // namespace superca::quad
