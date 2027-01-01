// Local superposition with shared Moore neighborhoods. Translations are
// checked as in SCP9. In the comoving frame test the B3/S23 rule itself.
// The portions which cannot be seen from the finite component need no work.
#pragma once
struct Patch {
    bool bits[5][5]{};
    bool next(int x,int y) const {
        int n=0;
        for(int i=x-1;i<=x+1;++i) for(int j=y-1;j<=y+1;++j) n+=bits[i][j];
        return n==3 || (bits[x][y] && n==4);
    }
};

// The tail of each residue has a fixed lattice base and band
// max(0,z+k*a). Its value can change only at the bulk boundary,
// on visiting a positive live band or on leaving one. For a different
// translating group include both a meeting and its next residue.
inline void chartEvents(std::vector<I>& times,const Chart& c,const Phase& f,
                        const Cut& cut,Pt q) {
    const auto& s=*cut.path;
    I slope=l1(s.axes)-s.stride;
    for(int n=s.lead;n<s.lead+s.stride;++n) {
        auto [i,j]=c.tile(q+scale(cut.delta-c.drift,n));
        need(locked(i,s.axes.x,c.hx) && locked(j,s.axes.y,c.hy));
        if(!slope) continue;
        I z=index(i)+index(j)-n-c.pad();
        if(slope>0 && z<=0) times.push_back(n+((-z)/slope+1)*s.stride);
        if(slope<0 && z>0) times.push_back(n+((z-1)/(-slope)+1)*s.stride);
        auto k=c.key(Wide(q.x)+I(n)*cut.delta.x,Wide(q.y)+I(n)*cut.delta.y,n);
        need(k.has_value());
        for(const auto& e:f.live) {
            if(!e.band || e.base!=k->base || !hits(z,slope,e.band)) continue;
            I t=n+((e.band-z)/slope)*s.stride;
            times.push_back(t);
            times.push_back(t+s.stride);
        }
    }
}

inline void checkContact(const Chart& c,const Phase& f,int r,const std::vector<Layer>& parts) {
    std::vector<std::vector<Pt>> phases;
    for(auto& layer:parts) phases.push_back(unpack(layer.plane[r].words));
    std::vector<I> times;
    for(std::size_t id=0;id<parts.size();++id) {
        const auto& layer=parts[id];
        const auto& s=*layer.cut.path;
        const auto v=layer.cut.delta;
        for(Pt p:phases[id]) {
            Patch moving,same;
            times.clear();
            for(int i=0;i<5;++i) for(int j=0;j<5;++j) {
                Pt q=p+Pt{i-2,j-2};
                moving.bits[i][j]=at(layer.plane[r].words,q);
                chartEvents(times,c,f,layer.cut,q);
                for(std::size_t k=id+1;k<parts.size();++k) {
                    Pt d=parts[k].cut.delta;
                    if(v==d) same.bits[i][j]|=at(parts[k].plane[r].words,q);
                    else for(Pt z:phases[k]) {
                        I n=meetingTime(q,v,z,d);
                        if(n>=0) {
                            times.push_back(n);
                            times.push_back(n+s.stride);
                        }
                    }
                }
            }
            auto check=[&](I n) {
                Patch rest,both;
                for(int i=0;i<5;++i) for(int j=0;j<5;++j) {
                    Pt q=p+Pt{i-2,j-2};
                    Wide x=q.x+Wide(n)*v.x,y=q.y+Wide(n)*v.y;
                    bool bit=same.bits[i][j] || f.at(c,x,y,n);
                    for(std::size_t k=id+1;!bit && k<parts.size();++k) {
                        Pt d=parts[k].cut.delta;
                        if(v!=d) bit=parts[k].plane[r].test(x-Wide(n)*d.x,y-Wide(n)*d.y);
                    }
                    rest.bits[i][j]=bit;
                    both.bits[i][j]=moving.bits[i][j] || bit;
                }
                need(!rest.bits[2][2]);
                for(int i=1;i<=3;++i) for(int j=1;j<=3;++j)
                    need(both.next(i,j)==(moving.next(i,j) || rest.next(i,j)));
            };
            for(int n=0;n<s.lead+s.stride;++n) check(n);
            std::sort(times.begin(),times.end());
            times.erase(std::unique(times.begin(),times.end()),times.end());
            for(I n:times) if(n>=s.lead+s.stride) check(n);
        }
    }
}
