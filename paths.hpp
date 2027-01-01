// Local non-interference for translating finite groups. A single separating
// half-plane may not exist. Test the 5x5 neighborhood of every moving cell
// against the core and every later group at *all* nonnegative cycle indices.
// Included in life64::regions after the chart decoder and phase table.
#pragma once
inline Layer verifyMotion(Board b,const Cut& a,const Chart& c,int p,
                          std::size_t& bytes,std::size_t budget) {
    a.path->validate(c,a.delta);
    Board end=recurrence::shift(b,a.delta);
    Stepper st;
    Layer result{a,{}};
    result.plane.reserve(p);
    for(int i=0;i<p;++i) {
        need(!b.empty() && population(b)<=4096);
        result.plane.emplace_back(b);
        bytes+=result.plane.back().bytes();
        need(bytes<=budget);
        st.step(b);
    }
    need(b==end);
    return result;
}

inline I meetingTime(Pt q,Pt v,Pt p,Pt d) {
    // q+n*v = p+n*d for a common integer n >= 0.
    Pt a=v-d,b=p-q;
    I i=a.x?b.x/a.x:a.y?b.y/a.y:0;
    return i>=0 && i*a.x==b.x && i*a.y==b.y ? i : -1;
}
inline bool meet(Pt q,Pt v,Pt p,Pt d) {
    return meetingTime(q,v,p,d)>=0;
}

inline bool hits(I z,I slope,int band) {
    if(!band) return z<=0 || slope<0;
    I n=slope?(band-z)/slope:0;
    return n>=0 && z+n*slope==band;
}

inline bool locked(I tile,int step,int cap) {
    return !step || (step>0 ? tile>=cap : tile<=-1-cap);
}

inline void checkRay(const Chart& c,const Phase& f,Pt q,const Cut& a) {
    const auto& s=*a.path;
    I slope=l1(s.axes)-s.stride;
    for(int n=0;n<s.lead+s.stride;++n) {
        auto loc=q+scale(a.delta-c.drift,n);
        auto k=c.key(Wide(q.x)+I(a.delta.x)*n,Wide(q.y)+I(a.delta.y)*n,n);
        need(k.has_value());
        if(n>=s.lead) {
            auto [i,j]=c.tile(loc);
            need(locked(i,s.axes.x,c.hx) && locked(j,s.axes.y,c.hy));
            // For n+stride*k the base is fixed. The unclipped outer
            // band is z+slope*k. Test even k far outside uint64_t.
            if(slope) {
                I z=index(i)+index(j)-n-c.pad();
                for(const auto& e:f.live)
                    if(e.base==k->base) need(!hits(z,slope,e.band));
                continue;
            }
        }
        need(!std::binary_search(f.live.begin(),f.live.end(),*k));
    }
}

inline void checkPaths(const Chart& c,const Phase& f,int r,const std::vector<Layer>& parts) {
    std::vector<std::vector<Pt>> phases;
    for(auto& a:parts) phases.push_back(unpack(a.plane[r].words));
    for(std::size_t i=0;i<parts.size();++i) {
        auto& a=parts[i].cut;
        for(Pt p:phases[i]) for(int x=-2;x<=2;++x) for(int y=-2;y<=2;++y) {
            Pt q=p+Pt{x,y};
            checkRay(c,f,q,a);
            for(std::size_t j=i+1;j<parts.size();++j)
                for(Pt z:phases[j]) need(!meet(q,a.delta,z,parts[j].cut.delta));
        }
    }
}
