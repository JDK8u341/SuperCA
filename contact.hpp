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

inline void checkContact(const Chart& c,const Phase& f,int r,const std::vector<Layer>& parts) {
    std::vector<std::vector<Pt>> phases;
    for(auto& layer:parts) phases.push_back(unpack(layer.plane[r].words));
    for(std::size_t id=0;id<parts.size();++id) {
        const auto& layer=parts[id];
        const auto& s=*layer.cut.path;
        const auto v=layer.cut.delta;
        // On every locked residue, the unclipped band must be constant.
        need(l1(s.axes)==s.stride);
        for(Pt p:phases[id]) {
            Patch moving,other;
            for(int i=0;i<5;++i) for(int j=0;j<5;++j) {
                Pt q=p+Pt{i-2,j-2};
                moving.bits[i][j]=at(layer.plane[r].words,q);
                for(std::size_t k=id+1;k<parts.size();++k) {
                    Pt d=parts[k].cut.delta;
                    if(v==d) other.bits[i][j]|=at(parts[k].plane[r].words,q);
                    else for(Pt z:phases[k]) need(!meet(q,v,z,d));
                }
            }
            for(int n=0;n<s.lead+s.stride;++n) {
                Patch rest,both;
                for(int i=0;i<5;++i) for(int j=0;j<5;++j) {
                    Pt q=p+Pt{i-2,j-2};
                    if(n>=s.lead) {
                        auto [x,y]=c.tile(q+scale(v-c.drift,n));
                        need(locked(x,s.axes.x,c.hx) && locked(y,s.axes.y,c.hy));
                    }
                    rest.bits[i][j]=other.bits[i][j] || f.at(c,Wide(q.x)+n*v.x,Wide(q.y)+n*v.y,n);
                    both.bits[i][j]=moving.bits[i][j] || rest.bits[i][j];
                }
                // p is live in the moving part. Do not count it twice.
                need(!rest.bits[2][2]);
                for(int i=1;i<=3;++i) for(int j=1;j<=3;++j)
                    need(both.next(i,j)==(moving.next(i,j) || rest.next(i,j)));
            }
        }
    }
}
