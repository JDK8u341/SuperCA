// A finite proof for a translated pair that eventually interacts.
// The incoming trajectories are separated by one support line until
// skip. A different support line keeps all three stages clear of the
// chart. Only the bounded middle interval needs a joint simulation.
#pragma once
inline I growthRate(const Chart& c,Pt h) {
    return project(c.drift,h)+std::max(std::abs(project(c.u,h)),std::abs(project(c.v,h)));
}

inline I least(const Board& b,Pt h) {
    need(!b.empty());
    return -greatest(b,Pt{}-h);
}

inline std::shared_ptr<Program> certifyMeeting(Board b,Chart c,int p,int t,std::size_t budget,
                                               const Meeting& m) {
    c.validate(p);
    m.validate(p);
    auto event=std::make_shared<Encounter>();
    event->spec=m;
    std::array<Board,2> x;
    for(int i=0;i<2;++i) {
        auto [high,low]=split(b,m.pair[i].cut());
        x[i]=std::move(high);
        b=std::move(low);
        event->before[i].reserve(p);
    }
    auto model=certify(b,c,p,t,budget);
    const Pt h=m.away,q=m.between;
    const I speed=growthRate(c,h);
    const I closing=project(m.pair[1].delta-m.pair[0].delta,q);
    const I gap=2*l1(h);
    if(m.skip) need(closing>=0);
    for(const auto& f:m.pair) need(project(f.delta,h)>=speed);
    std::size_t bytes=model->bytes()+sizeof(Encounter);
    auto keep=[&](std::vector<Plane>& dest,const Board& cells) {
        need(population(cells)<=65536);
        dest.emplace_back(cells);
        bytes+=dest.back().bytes();
        need(bytes<=budget);
    };
    std::array<Stepper,2> engines;
    Stepper core;
    std::vector<I> edge;
    edge.reserve(p);
    for(int r=0;r<p;++r) {
        need(!b.empty());
        edge.push_back(greatest(b,h)+gap);
        for(int i=0;i<2;++i) {
            need(least(x[i],h)>edge.back());
            keep(event->before[i],x[i]);
        }
        if(m.skip) {
            // The smallest margin is at the last independent cycle.
            need(least(x[0],q)>greatest(x[1],q)+2*l1(q)+(m.skip-1)*closing);
        }
        for(int i=0;i<2;++i) engines[i].step(x[i]);
        core.step(b);
    }
    for(int i=0;i<2;++i) {
        auto& initial=event->before[i][0].words;
        auto d=m.pair[i].delta;
        need(x[i]==recurrence::shift(initial,d));
        x[i]=recurrence::shift(initial,scale(d,m.skip));
    }
    // join also checks disjointness at the entry time.
    Board z=recurrence::join(x[0],x[1]);
    Stepper both;
    event->joint.reserve((m.span+1)*p);
    for(int j=0;j<=m.span;++j) for(int r=0;r<p;++r) {
        if(!z.empty()) need(least(z,h)>edge[r]+(m.skip+j)*speed);
        keep(event->joint,z);
        both.step(z);
    }
    auto& final=event->joint[m.span*p].words;
    need(z==recurrence::shift(final,m.outgoing));
    need(project(m.outgoing,h)>=speed);
    for(int r=0;r<p;++r) {
        Polynomial bound=model->phase[r].count;
        bound.base+=2*65536;
        need(bound.fits((Wide(UINT64_MAX)-t-r)/p));
    }
    model->meeting=std::move(event);
    need(model->bytes()<=budget);
    return model;
}
