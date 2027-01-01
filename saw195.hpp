// A checked, pattern-specific random-access index for the 62 x 56 Sawtooth 195.
// Include in one translation unit. See SAW195.md for the induction and source.
#pragma once
#ifndef LIFE64_NO_MAIN
#define LIFE64_NO_MAIN
#endif
#include "life64.cpp"

namespace life64 {
class Saw195 {
    // D(a) = (-a,a). A tick is 120 generations. Only the stream is repeated.
    static constexpr int tick = 120;
    enum Part { Core, Ship, First, Contact, Pull, Close, NumParts };
    std::shared_ptr<const Data> data;
    explicit Saw195(std::shared_ptr<const Data> p):data(std::move(p)) {}

    static void check(bool ok, const char* what) {
        if (!ok) throw std::runtime_error(std::string("Saw195 certificate failed: ")+what);
    }
    static Board moveBy(const Board& b,int a) {
        auto ps=unpack(b);
        for(auto& p:ps) p=p+Pt{-a,a};
        return pack(std::move(ps));
    }
    static Board join(std::initializer_list<Board> bs) {
        std::vector<Pt> ps;
        for(const auto& b:bs) {
            auto v=unpack(b);
            ps.insert(ps.end(),v.begin(),v.end());
        }
        auto z=pack(ps);
        check(population(z)==I(ps.size()),"overlapping templates");
        return z;
    }
    // Translation by D(a) adds 2a to z = y-x. A gap > 4 implies that no
    // radius-one neighborhood can see cells from both component boards.
    struct Range { int lo=INT32_MAX,hi=INT32_MIN; };
    static Range range(const Board& b) {
        Range z;
        for(Pt p:unpack(b)) {
            z.lo=std::min(z.lo,p.y-p.x);
            z.hi=std::max(z.hi,p.y-p.x);
        }
        check(z.lo<=z.hi,"empty template");
        return z;
    }
    static void apart(Range left,Range right,int minShift,const char* what) {
        check(right.lo+2*minShift-left.hi>4,what);
    }

public:
    static constexpr Pt probe{19,59};
    static constexpr Wide nextReset(Wide r) { return 121*r+4560; }
    static Saw195 compile(const Board& b) {
        check(population(b)==195,"initial population");
        std::vector<Pt> ship,core;
        for(auto p:unpack(b)) {
            check(p.x>=0 && p.x<64 && p.y>=0 && p.y<64,"input bounds");
            bool sw=(p.y>=31 && p.x<=19) || (p.y>=43 && p.x<=22);
            (sw?ship:core).push_back(p);
        }
        Board S=pack(ship),C0=pack(core);
        check(ship.size()==58 && join({C0,S})==b,"initial cut");
        auto d=std::make_shared<Data>();
        d->groups.resize(NumParts);
        Stepper sim;
        // Store phases 0..n-1. Return the actual endpoint, never a hash.
        auto run=[&](Part part,Board a,int n) {
            auto& phase=d->groups[part].phase;
            for(int i=0;i<n;++i) {
                phase.emplace_back(a);
                d->bytes+=phase.back().bytes();
                sim.step(a);
            }
            return a;
        };
        const int sizes[NumParts]={2*tick,tick,3*tick,3*tick,29*tick,35*tick};
        for(int i=0;i<NumParts;++i) d->groups[i].phase.reserve(sizes[i]);

        // C_i -> C_(1-i) + G. G -> G[30]. S -> S[24].
        auto end=run(Core,C0,tick);
        std::vector<Pt> rem,pair;
        for(auto p:unpack(end)) (p.y>=59?pair:rem).push_back(p);
        auto C1=pack(rem),G=pack(pair);
        check(pair.size()==10 && end==join({C1,G}),"emission 0");
        check(run(Core,C1,tick)==join({C0,G}),"emission 1");
        check(run(Ship,S,tick)==moveBy(S,24),"ship displacement");
        d->drift={-30,30};
        Board g=G;
        std::array<Range,tick> gRange,sRange;
        d->stream.reserve(tick);
        for(int a=0;a<tick;++a) {
            d->stream.push_back(unpack(g));
            d->bytes+=sizeof(std::vector<Pt>)+d->stream.back().capacity()*sizeof(Pt);
            gRange[a]=range(g);
            sRange[a]=range(d->groups[Ship].phase[a].words);
            sim.step(g);
        }
        check(g==moveBy(G,30),"glider displacement");

        // At a reset R, h=R/30 is even. First handle h=0 directly.
        const auto B=pack({{-23,88},{-22,88},{-23,89},{-22,89}});
        const auto tail=join({C1,G,B});
        check(run(First,b,3*tick)==join({tail,moveBy(S,72)}),"initial collision");
        check(run(Close,tail,35*tick)==C0,"return to core");

        // For h>0, contact starts after h ticks. In coordinates relative
        // to D(30h), an incoming pair at D(-30) arrives at each tick end.
        const auto incoming=moveBy(G,-30);
        Board A=join({S,incoming});
        for(int i=0;i<3;++i) A=join({run(Contact,A,tick),incoming});
        const auto K=join({incoming,G,B});
        check(A==join({K,moveBy(S,72)}),"contact endpoint");

        // One 29-tick pull consumes 30 pairs and retracts the block by
        // 30 diagonal cells. The next pull borrows one more pair from
        // the remaining train. At q=1 the result is instead the tail.
        auto k=K;
        for(int i=0;i<29;++i) k=join({run(Pull,k,tick),incoming});
        check(k==moveBy(join({G,B}),-30),"pull endpoint");

        // Check every intermediate phase, using the closest allowed
        // position of each neighbor. Extra distance only widens the gap.
        constexpr int probeZ=probe.y-probe.x;
        for(int a=0;a<tick;++a) {
            Range u=gRange[a],s=sRange[a];
            apart(u,u,30,"adjacent pairs");
            apart(u,s,36,"last pair / receding ship");
            check(u.lo>probeZ && s.lo+2*72>probeZ,"pair or ship at probe");
            for(int i=0;i<2;++i) {
                const auto& c=d->groups[Core].phase[i*tick+a].words;
                check(!at(c,probe),"core at probe");
                apart(range(c),u,0,"core / pair");
                apart(range(c),s,6*152,"core / receding ship");
            }
        }
        for(int part:{Contact,Pull}) {
            for(int i=0;i<sizes[part];++i) {
                const int a=i%tick;
                Range head=range(d->groups[part].phase[i].words);
                // Relative to the head, the nearest outside pair is at
                // D(-60). For q=1 in Pull there is no outside pair.
                apart(gRange[a],head,60,"last outside pair / head");
                const int offset=part==Contact ? 30*152 : 30;
                for(int j=0;j<2;++j)
                    apart(range(d->groups[Core].phase[j*tick+a].words),
                          head,offset,"core / head");
                check(head.lo+2*offset>probeZ,"head at probe");
                if(part==Pull)
                    apart(head,sRange[a],72+24*(i/tick),"head / receding ship");
            }
        }
        for(const auto& p:d->groups[First].phase)
            check(!at(p.words,probe),"opening at probe");
        for(int i=0;i<sizes[Close];++i) {
            const auto& z=d->groups[Close].phase[i].words;
            apart(range(z),sRange[i%tick],72+24*(i/tick),"tail / receding ship");
            check(at(z,probe)==(i==sizes[Close]-26),"pulse");
        }
        return Saw195(std::move(d));
    }

    // Counted like life64::World::indexBytes (stored planes and stream).
    std::size_t indexBytes() const { return data->bytes; }

    static Wide resetAt(U t) {
        Wide r=0;
        while(nextReset(r)<=Wide(t)) r=nextReset(r); // at most 8 iterations for u64
        return r;
    }
    Frame operator[](U t) const {
        const Wide R=resetAt(t),h=R/30,elapsed=Wide(t)-R;
        const Wide m=elapsed/tick;
        const int a=int(elapsed%tick);
        Frame f(data);
        auto add=[&](Part part,int phase,Wide shift=0) {
            f.add(data->groups[part].phase[phase],-shift,shift);
        };
        auto train=[&](Wide count) {
            f.cycles=U(count);
            f.phaseIndex=unsigned(a);
        };
        const Wide shipShift=6*h+24*m;
        if(!h && m<3) {
            add(First,int(elapsed));
        } else if(m>=30*h+3) {
            add(Close,int(m-30*h-3)*tick+a);
            add(Ship,a,shipShift);
        } else {
            add(Core,int(m%2)*tick+a);
            if(m<h) {
                train(m);
                add(Ship,a,shipShift);
            } else if(m<h+3) {
                train(h-1);
                add(Contact,int(m-h)*tick+a,30*h);
            } else {
                const Wide progress=m-h-3,q=h-progress/29;
                train(q-1);
                add(Pull,int(progress%29)*tick+a,30*q);
                add(Ship,a,shipShift);
            }
        }
        return f;
    }
};
} // namespace life64
