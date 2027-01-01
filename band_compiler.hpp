// Second-stage search. Once ordinary certificates have had their chance,
// retain sparse checkpoints, not a hash table for every intermediate frame.
#pragma once
namespace bands {

inline bool quadratic(const std::vector<I>& counts,int end,int p) {
    if(end<4*p) return false;
    for(int t=end-1;t>=end-p;--t) {
        I d=counts[t]-2*counts[t-p]+counts[t-2*p];
        if(d<=0 || d!=counts[t-p]-2*counts[t-2*p]+counts[t-3*p]) return false;
    }
    return true;
}

inline std::shared_ptr<Program> solve(Journal& h,int end,int p,std::size_t budget) {
    const int base=end-2*p;
    if(h.counts[base]<=0 || h.counts[base]>2000000 || h.counts[end]>2000000) return {};
    Triple t={Observation(h.restore(base)),Observation(h.restore(base+p)),Observation(h.restore(end))};
    auto attempt=[&](const Triple& sample,const Proposal& a,Bend bend,Fork fork={}) -> std::shared_ptr<Program> {
        FailPairs extra;
        std::vector<int> failed;
        // Each counterexample adds a whole pair of snapshots, including
        // failed alignments of dead cells, to the next inference problem.
        for(int round=0;round<12;++round) {
            int r=-1;
            try {
                Infer trial(sample,a);
                trial.extra=&extra;
                trial.initialOnly=fork.active();
                auto m=trial.run(p);
                m.bend=bend;
                m.fork=fork;
                m.validate(p);
                const auto& start=t[0].state.words;
                match(m,start,t[1].state.words,learn(m,start));
                auto weights=validateCycle(start,m,base,p,r);
                auto out=std::make_shared<Program>();
                out->m=std::move(m);out->p=p;out->base=base;
                out->refinements=round;
                out->weights=std::move(weights);
                auto extraBytes=out->overhead();
                need(extraBytes<budget);
                h.fit(budget-extraBytes);
                h.truncate(base+p);
                out->history=std::move(h);
                return out;
            } catch(const Reject&) {
                if(r<=0 || r>=p || std::find(failed.begin(),failed.end(),r)!=failed.end()) break;
                failed.push_back(r);
                auto snapshot=[&](int t) {
                    Board b=h.restore(t);
                    if(bend.active()) b=bend.to(b);
                    if(fork.active()) b=fork.to(a.grid,b,(t-base)/p,a.advance);
                    return Observation(std::move(b));
                };
                try { extra.push_back({snapshot(base+r),snapshot(base+r+p)}); }
                catch(const Reject&) {break;}
            }
        }
        return {};
    };
    auto candidates=hypotheses(t,p);
    int tested=0;
    for(const auto& a:candidates) {
        if(++tested>16) break;
        if(auto result=attempt(t,a,{})) return result;
    }
    // A moving front with two oblique supporting velocities can fill
    // both sides of a central axis. Test a family of candidate seams.
    auto vs=vertices(t,p);
    auto known=[&](Pt q){return std::find(vs.begin(),vs.end(),q)!=vs.end();};
    for(Pt tip:vs) {
        if((tip.x==0)==(tip.y==0)) continue;
        int speed=magnitude(tip);
        if(speed%2 || speed/2<halo) continue;
        Pt e{tip.x/speed,tip.y/speed},v{-e.y,e.x};
        int k=speed/2;
        if(!known(scale(e+v,k)) || !known(scale(e-v,k))) continue;
        Proposal a{{{2,0},{0,1}},0,k,k,{-k,0,k},0};
        a.grid.init(p);
        I minY=INT64_MAX,maxY=INT64_MIN;
        for(auto q:t[0].pts) {
            I y=regions::project(q,v);
            minY=std::min(minY,y); maxY=std::max(maxY,y);
        }
        int center=int((minY+maxY)/2);
        std::vector<int> offsets{0};
        for(int gap=1;gap<=std::min<I>(2048,maxY-minY);gap*=2) {
            offsets.push_back(gap);offsets.push_back(-gap);
        }
        for(int offset:offsets) {
            Bend bend{e,center+offset};
            if(std::abs(bend.seam)>10500000) continue;
            auto point=[&](int j){return Observation(bend.to(t[j].state.words));};
            Triple sample={point(0),point(1),point(2)};
            if(auto result=attempt(sample,a,bend)) return result;
        }
    }
    // Look for two fronts with a common projection on U, and an
    // exposed transverse speed on V. The direction and sign of each
    // axis, the opening rate and the split are inferred from snapshots.
    if(vs.size()<3 || vs.size()>10) return {};
    for(auto tip:vs) for(auto side:vs) {
        int R=magnitude(tip),B=magnitude(side);
        if(R<2*halo || det(tip,side)==0) continue;
        Grid g{{tip.x/R,tip.y/R},{side.x/B,side.y/B}};
        try {g.init(p);} catch(const Reject&) {continue;}
        for(auto head:vs) {
            if(head==tip || head==side) continue;
            auto delta=head-tip;
            int jump=magnitude(delta);
            if(jump>p || I(jump)*regions::norm(g.v)>p || delta!=scale(g.v,jump)) continue;
            for(int d=2;d<=8;++d) {
                if(R%d) continue;
                int a=R/d,w=R-a;
                if(a<halo || jump%w) continue;
                int slope=jump/w;
                // Find a transverse gap in a strip by the leading edge.
                // At cycle one, extrapolate the upper strand back to its
                // intersection with the lower one at the moving hinge.
                int last=-inf;
                for(Pt q:t[1].pts) last=std::max(last,g.tile(q).first);
                std::vector<std::pair<int,int>> edge;
                for(Pt q:t[1].pts) {
                    auto [i,j]=g.tile(q);
                    if(i>=last-std::min(a,w)/2) edge.emplace_back(j,i);
                }
                std::sort(edge.begin(),edge.end());
                std::size_t at=0;
                int gap=0;
                for(std::size_t i=1;i<edge.size();++i) {
                    int dy=edge[i].first-edge[i-1].first;
                    if(dy>gap) {gap=dy;at=i;}
                }
                if(gap<2*halo) continue;
                I offset=INT64_MAX;
                for(std::size_t i=at;i<edge.size();++i)
                    offset=std::min(offset,I(edge[i].first)-I(slope)*edge[i].second);
                Proposal prop{g,0,a,R,{0,B},0};
                for(int margin:{8,32,2,128,1,512}) {
                    if(margin>=gap) continue;
                    int y=edge[at-1].first+margin;
                    I x=-floorDiv(offset-y,slope)+8*margin;
                    if(x< -maxAddress || x>maxAddress || std::abs(y)>maxAddress) continue;
                    Fork fork{int(x),y,slope};
                    try {
                        auto point=[&](int j){return Observation(fork.to(g,t[j].state.words,j,a));};
                        Triple sample={point(0),point(1),point(2)};
                        if(auto result=attempt(sample,prop,{},fork)) return result;
                    } catch(const Reject&) {}
                }
            }
        }
    }
    return {};
}

inline void install(Data& d,std::shared_ptr<Program> result) {
    d=Data{};
    d.stop=result->base;
    d.reason="certified_bands";
    d.bytes=result->bytes();
    d.band=std::move(result);
}

// current is exactly generation prefix.size(). The generation limit also
// bounds observations made by this search. The index cap includes saved
// boards, populations, polynomial parameters, and all allocated capacities.
inline bool deep(Data& d,const Board& current,int limit,std::size_t budget) {
    int t=int(d.prefix.size());
    if(t<16 || budget<8192 || current.empty() || d.prefix.front().count==0) return false;
    auto prog=std::make_shared<Program>();
    auto& h=prog->history;
    std::size_t reserve=prog->overhead();
    if(reserve>=budget) return false;
    const std::size_t space=budget-reserve;
    try {
        for(const auto& f:d.prefix) h.append(f.words,space);
        h.append(current,space);
    } catch(const Reject&) {return false;}
    bool further=t<limit;
    if(further) d=Data{};
    Stepper sim;
    Board b=current;
    int previous=0;
    std::string cause="generation_limit";
    for(;;) {
        if(t==limit || t%256==0 || previous==0) {
            int tried=0;
            for(int p=2;p<=std::min(maxSpeed,t/4);++p) {
                int end=t-t%p;
                if(end<=previous || !quadratic(h.counts,end,p)) continue;
                if(++tried>6) break;
                if(auto result=solve(h,end,p,budget)) {
                    install(d,std::move(result));
                    return true;
                }
            }
            previous=t;
        }
        if(t>=limit) break;
        if(h.counts.back()>2000000 || b.empty()) {cause="search_limit";break;}
        sim.step(b);
        // Check capacity *before* insertion so failure leaves all accepted
        // snapshots accessible, including the last generation.
        std::size_t needBytes=sizeof(I)*(h.counts.size()+1);
        if(needBytes+sizeof(Journal)>=space) {cause="memory_limit";break;}
        try {h.append(b,space);}
        catch(const Reject&) {
            h.truncate(t+1);
            cause="memory_limit";
            break;
        }
        ++t;
    }
    if(!further) return false;
    prog->base=t;
    d.stop=t;d.reason=cause;
    d.bytes=prog->bytes();
    d.band=std::move(prog);
    return true;
}
} // namespace bands
