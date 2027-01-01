// A diverging pair of head lanes. At longitudinal tile i and cycle n,
// lift every tile at or above split by slope * max(0, i-hinge-n*advance).
// The new empty strip must contain no live cells, including at cycle 0.
#pragma once
struct Fork {
    int hinge=0,split=0,slope=0;
    bool active() const {return slope!=0;}
    template<class Z> Z lift(Z i,Z n,int a) const {
        return slope*std::max<Z>(0,i-hinge-n*a);
    }
    template<class Z> bool flatten(Z i,Z& j,Z n,int a) const {
        if(j<split) return true;
        j-=lift(i,n,a);
        return j>=split;
    }
    template<class Z> Z raised(Z i,Z j) const {
        return j<split?j:j+lift(i,Z(0),0);
    }
    bool applies(int i,int j) const {return j>=split && i>=hinge;}
    void validate(const Grid& grid,const Road& left,const Road& right,int cut,int a,int p) const {
        need(0<slope && slope<=p && -maxAddress<=split && split<=maxAddress);
        need(cut+a<=hinge && hinge<=maxAddress);
        need(left.gaps.empty() && right.gaps.size()==1);
        auto g=right.gaps.front();
        need(hinge+4<=g.cut && a==g.lo);
        I jump=I(slope)*g.width();
        need(jump*regions::norm(grid.v)<=p);
        need(inside(scale(grid.u,g.hi)+scale(grid.v,int(jump)),p));
    }
    // Search uses the flat snapshots. Discard a hypothesis if it would
    // drop even one cell or require an out-of-range address.
    Board to(const Grid& grid,Board const& board,int n,int a) const {
        auto ps=unpack(board);
        for(auto& q:ps) {
            auto [i,j]=grid.tile(q);
            if(j<split) continue;
            I delta=lift(I(i),I(n),a);
            need(j-delta>=split);
            auto z=wide(q)-scaled(grid.v,delta);
            need(z.x>=-maxAddress && z.x<=maxAddress && z.y>=-maxAddress && z.y<=maxAddress);
            q={int(z.x),int(z.y)};
        }
        return pack(ps);
    }
};
