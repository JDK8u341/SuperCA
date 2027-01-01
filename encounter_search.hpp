// Proposals only. The verifier reconstructs both travellers from the
// checkpoint and checks every bound, phase and return translation.
#pragma once
inline std::shared_ptr<Program> tryMeeting(const Board& start,const Board& core,Chart c,
        const Flight& a,const Flight& b,int p,int t,std::size_t budget) {
    Meeting m;
    m.pair={Traveller{a.lo,a.hi,a.delta},Traveller{b.lo,b.hi,b.delta}};
    recurrence::Track left,right;
    recurrence::evolve(a.cells,p,&left);
    recurrence::evolve(b.cells,p,&right);
    const Pt relative=b.delta-a.delta;
    if(relative==Pt{}) return {};
    std::vector<Pt> possible;
    // Maximize the number of entire cycles that are disjoint by a
    // support line. A switch at cycle zero is valid for close arrivals.
    m.between={1,0};
    for(int i=-2;i<=2;++i) for(int j=-2;j<=2;++j) if(std::gcd(i,j)==1) {
        const Pt h{i,j};
        I rate=growthRate(c,h);
        if(rate<=std::min(project(a.delta,h),project(b.delta,h)) &&
           std::min(least(a.cells,h),least(b.cells,h))>greatest(core,h)+2*l1(h))
            possible.push_back(h);
        I approach=project(relative,h);
        if(approach<=0) continue;
        I n=10000000/p;
        for(int r=0;r<p && n>m.skip;++r) {
            I margin=least(left[r],h)-greatest(right[r],h)-2*l1(h);
            n=std::min(n,margin>0 ? 1+(margin-1)/approach : 0);
        }
        if(n>m.skip) {m.skip=int(n);m.between=h;}
    }
    if(possible.empty()) return {};
    Board z=recurrence::join(recurrence::shift(a.cells,scale(a.delta,m.skip)),
                             recurrence::shift(b.cells,scale(b.delta,m.skip)));
    for(int j=1;j<=std::min(32,8192/p);++j) {
        z=recurrence::evolve(std::move(z),p);
        try {
            if(z.empty()) m.outgoing=a.delta;
            else {
                // A translation over the chart period closes the tail.
                // Local simulation is bounded independently of skip.
                auto next=recurrence::evolve(z,p);
                m.outgoing=recurrence::translation(z,next);
            }
        } catch(const Reject&) {continue;}
        m.span=j;
        for(auto h:possible) try {
            m.away=h;
            if(!z.empty() && project(m.outgoing,h)<growthRate(c,h)) continue;
            return certifyMeeting(start,c,p,t,budget,m);
        } catch(const Reject&) {}
        // The outgoing equality already fixes all future translates.
        break;
    }
    return {};
}
