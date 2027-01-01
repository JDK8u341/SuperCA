// Overlapping-square space/time decomposition. Subproblems consume
// only cells inside a supplied halo. Every lookup uses a canonical id.
#pragma once
#include "tiles.hpp"

namespace superca::quad {

struct Memo {
    Bits ticks=0;
    std::vector<Id> dest;
    Id& at(Budget& budget,Bits dt,Id id) {
        if(ticks!=dt) {
            ticks=dt;
            dest.clear();
        }
        if(id>=dest.size()) {
            std::size_t need=std::bit_ceil(std::size_t(id)+1);
            if(need>dest.capacity()) {
                budget.grow(need*sizeof(Id));
                budget.used-=dest.capacity()*sizeof(Id);
                dest.reserve(need);
            }
            dest.resize(need,missing);
        }
        return dest[id];
    }
};

class Jump {
    friend class Recorder;
    std::array<Memo,64> shortStep;
    Memo crop;
    Raster patch;
    Grid split(unsigned d,Four input) const {
        Grid g;
        for(int i=0;i<4;++i) g.q[i]=pool.child(d-1,input[i]);
        return g;
    }
    Id base(Four q,unsigned dt,bool upper) {
        std::array<RowData,4> tiles;
        for(int j=0;j<4;++j) tiles[j]=pool.tiles[q[j]];
        pool.kernel.evolve(tiles,(b+unsigned(upper))/2,dt,patch.data());
        return pool.leaf(patch);
    }

    Id inner(unsigned d,Id id,Bits dt,bool upper) {
        if(!id) return 0;
        Branch& node=pool.branch(d,id);
        if(!dt && d>1) return pool.join(d-1,split(d,node.child).box(1,1));
        Bits full=capacity(d);
        // The second stage always uses the ceiling offset at the
        // bottom level. A short positive step occurs only at that stage.
        Id& result=dt==full ?
            (d==1 && (b&1) && upper ? node.other : node.target) :
            (dt ? shortStep[d].at(pool.budget,dt,id) : crop.at(pool.budget,0,id));
        if(result!=missing) return result;
        ++computed[d];
        if(d==1) return result=base(node.child,unsigned(dt),upper);
        Grid g=split(d,node.child);
        Bits a=dt>full/2 ? full/2 : 0;
        Bits c=dt-a;

        // Nine adjacent intermediate squares. The four corners reuse
        // the original quadrants without re-interning them.
        Id mid[9];
        for(unsigned y=0;y<3;++y) for(unsigned x=0;x<3;++x) {
            Id p=(x|y)&1 ? pool.join(d-1,g.box(x,y)) : node.child[x/2+y];
            mid[x+3*y]=inner(d-1,p,a,false);
        }
        Four out;
        for(unsigned i=0;i<4;++i) {
            auto p=mid+(i%2)+3*(i/2);
            Id z=pool.join(d-1,{p[0],p[1],p[3],p[4]});
            out[i]=inner(d-1,z,c,true);
        }
        return result=pool.join(d-1,out);
    }
public:
    Pool pool;
    const unsigned b,quantum;
    std::array<Bits,64> computed{};
    Jump(unsigned side,unsigned dt,std::size_t bytes):
        pool(side,bytes),b(side),quantum(dt) {
        ensure(dt && dt<=side/2,"a leaf step must lie in [1, floor(tile/2)]");
        patch.resize(pool.kernel.words);
    }
    // Maximum duration for a centered half-width result from depth d.
    Bits capacity(unsigned d) const {
        if(!d || d>=64 || quantum>(UINT64_MAX>>(d-1)))
            throw std::overflow_error("jump depth out of range");
        return Bits(quantum)<<(d-1);
    }
    // Remove a ring only when all twelve exterior grandchildren are
    // identically zero. The center of the embedding never moves.
    Frame reduce(Frame f) {
        while(f.d>1) {
            Four q=pool.child(f.d,f.id),next;
            for(unsigned i=0;i<4;++i) {
                auto a=pool.child(f.d-1,q[i]);
                next[i]=a[3-i];
                a[3-i]=0;
                if(a!=Four{}) return f;
            }
            Coord margin=f.width(b)/4;
            f={f.x+margin,f.y+margin,f.d-1,pool.join(f.d-1,next)};
        }
        return f;
    }
    Frame advance(Frame f,Bits dt) {
        if(!dt) return f;
        Coord width=f.width(b);
        if(!f.d || dt>capacity(f.d+1)) throw std::logic_error("jump exceeds halo");
        if(width>INT64_MAX/2 || f.x<INT64_MIN+width/2 || f.y<INT64_MIN+width/2 ||
           f.x>INT64_MAX-width-width/2 || f.y>INT64_MAX-width-width/2)
            throw std::overflow_error("expanded board exceeds the address range");
        Four out;
        for(unsigned i=0;i<4;++i) {
            Four q{};
            q[3-i]=f.id;
            out[i]=inner(f.d+1,pool.join(f.d+1,q),dt,false);
        }
        return {f.x-width/2,f.y-width/2,f.d+1,pool.join(f.d+1,out)};
    }
};

} // namespace superca::quad
