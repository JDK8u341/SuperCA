// Convert M2 to an arbitrary base tile width. A destination square sees
// at most four input squares of one size, regardless of its alignment.
#pragma once
#include "pool.hpp"
#include <unordered_map>

namespace superca::quad {

struct Frame {
    Coord x,y;
    unsigned d;
    Id id;
    bool operator==(const Frame&) const=default;
    Coord width(unsigned b) const {
        if(d>=63 || b>std::uint64_t(INT64_MAX)>>d)
            throw std::overflow_error("spatial extent exceeds the address range");
        return Coord(b)<<d;
    }
};

struct Grid {
    Four q[4];
    Id get(unsigned x,unsigned y) const {
        return q[(x>>1)+(y&2)][(x&1)+2*(y&1)];
    }
    Four box(unsigned x,unsigned y) const {
        return {get(x,y),get(x+1,y),get(x,y+1),get(x+1,y+1)};
    }
};

class Import {
    Pool& store;
    const Cells& file;
    const unsigned b,cols,m;
    Raster tile;
    std::vector<Id> aligned;
    void paint(unsigned l,Id id,int x,int y) {
        if(!id || x>=int(b) || y>=int(b) || x+(1<<l)<=0 || y+(1<<l)<=0) return;
        if(l>3) {
            auto q=children(l,id);
            int h=1<<(l-1);
            for(int i=0;i<4;++i) paint(l-1,q[i],x+h*(i%2),y+h*(i/2));
        } else {
            Bits s=file.nodes[id].bits;
            int ox=std::max(0,x);
            Bits active=maskBelow(std::min(8,int(b)-ox));
            for(int i=std::max(0,-y);i<std::min(8,int(b)-y);++i) {
                Bits a=(((s>>(8*i))&255)>>(ox-x))&active;
                setBits(tile.data()+(y+i)*cols,cols,ox,a);
            }
        }
    }
    Four children(unsigned l,Id id) const {
        if(l>file.level()) return {id,0,0,0};
        return file.nodes[id].child;
    }
    Id rec(unsigned d,Four src,Coord x,Coord y) {
        Coord s=Coord(1)<<(m+d),w=Coord(b)<<d;
        if(x<=s-w) src[1]=src[3]=0;
        if(y<=s-w) src[2]=src[3]=0;
        if(src==Four{}) return 0;
        // For a power-of-two width >= 8 every input subtree converts once.
        if(!aligned.empty() && m+d<=file.level()) {
            Id& result=aligned[src[0]];
            if(result==missing) result=build(d,src,x,y,s,w);
            return result;
        }
        return build(d,src,x,y,s,w);
    }
    Id build(unsigned d,Four src,Coord x,Coord y,Coord s,Coord w) {
        if(!d) {
            std::fill(tile.begin(),tile.end(),0);
            for(int i=0;i<4;++i)
                paint(m,src[i],int(s*(i%2)-x),int(s*(i/2)-y));
            return store.leaf(tile);
        }
        Grid g;
        for(int i=0;i<4;++i) g.q[i]=children(m+d,src[i]);
        Four q;
        Coord h=s/2;
        for(unsigned j=0;j<4;++j) {
            Coord u=x+(j%2)*(w/2),v=y+(j/2)*(w/2);
            q[j]=rec(d-1,g.box(unsigned(u>>(m+d-1)),unsigned(v>>(m+d-1))),u&(h-1),v&(h-1));
        }
        return store.join(d,q);
    }
public:
    Import(Pool& pool,const Cells& input):store(pool),file(input),b(pool.kernel.b),
        cols(pool.kernel.cols),m(std::max(3u,unsigned(std::bit_width(b-1)))),tile(pool.kernel.words) {}
    Frame read() {
        unsigned d=1;
        while((Count(b)<<d)<(Count(1)<<file.level())) ++d;
        ensure(m+d<=62,"input extent too large for this tile width");
        if(b==(1u<<m)) aligned.assign(file.nodes.size(),missing);
        Id key=rec(d,{file.root(),0,0,0},0,0);
        return {file.originX(),file.originY(),d,key};
    }
};

class Picture {
    const Pool& pool;
    const unsigned b,cols;
    std::unordered_map<Bits,Count> counts;
    Count mass(unsigned d,Id a) {
        if(!a) return 0;
        Bits key=(Bits(d)<<32)|a;
        auto it=counts.find(key);
        if(it!=counts.end()) return it->second;
        Count n=0;
        if(d) for(Id c:pool.child(d,a)) n+=mass(d-1,c);
        else for(Bits z:pool.tiles[a]) n+=std::popcount(z);
        counts.emplace(key,n);
        return n;
    }
public:
    explicit Picture(const Pool& store):pool(store),b(store.kernel.b),cols(store.kernel.cols) {}
    Count population(Frame f) {return mass(f.d,f.id);}
    bool at(Frame f,Coord x,Coord y) const {
        if(x<f.x || y<f.y) return false;
        Bits i=Bits(x)-Bits(f.x),j=Bits(y)-Bits(f.y);
        if(i>=Bits(f.width(b)) || j>=Bits(f.width(b))) return false;
        Bits tx=i/b,ty=j/b;
        Id key=f.id;
        for(unsigned d=f.d;key && d>0;--d)
            key=pool.child(d,key)[((tx>>(d-1))&1)+2*((ty>>(d-1))&1)];
        if(!key) return false;
        auto bits=pool.tiles[key];
        return (bits[(j%b)*cols+(i%b)/64]>>((i%b)&63))&1;
    }
    // Subset plus equal finite cardinality is full board equality.
    bool equals(Frame frame,const Cells& other) {
        if(population(frame)!=other.stats().population) return false;
        bool ok=true;
        other.blocks([&](Coord x,Coord y,Bits mask){
            while(ok && mask) {
                int z=std::countr_zero(mask);
                ok=at(frame,x+z%8,y+z/8);
                mask&=mask-1;
            }
        });
        return ok;
    }
};

} // namespace superca::quad
