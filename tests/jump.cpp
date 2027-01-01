// Compare the recursive centered steps to a direct infinite-plane update.
// Cases cover odd/even splits, zero first stages, repeated cache use and
// live cells escaping all four sides of the input square.
#include "../quad/jump.hpp"
#include <iostream>
#include <random>
#include <unordered_map>
#include <unordered_set>

using namespace superca::quad;
struct XY {
    int x,y;
    bool operator==(const XY&) const=default;
};
struct Hash {
    std::size_t operator()(XY p) const {return mix((Bits(unsigned(p.x))<<32)|unsigned(p.y));}
};
using Board=std::unordered_set<XY,Hash>;
static Board step(const Board& a) {
    std::unordered_map<XY,unsigned,Hash> count;
    for(auto [x,y]:a) for(int i=-1;i<=1;++i) for(int j=-1;j<=1;++j)
        if(i || j) ++count[{x+i,y+j}];
    Board b;
    for(auto [p,n]:count) if(n==3 || (n==2 && a.contains(p))) b.insert(p);
    return b;
}
static Cells seed(Bits bits) {
    Cells s;
    s.nodes.push_back({{},bits,3});
    return s;
}
static unsigned checks=0;
static void check(Jump& jump,Frame f,const Board& b) {
    Picture p(jump.pool);
    ensure(p.population(f)==b.size(),"population mismatch");
    for(auto x:b) ensure(p.at(f,x.x,x.y),"cell mismatch");
    ++checks;
}
static void test(unsigned side,unsigned q,Cells s,unsigned end) {
    Jump jump(side,q,96ull<<20);
    Frame f=Import(jump.pool,s).read();
    std::vector<Board> seq(1);
    s.blocks([&](Coord x,Coord y,Bits a){
        for(;a;a&=a-1) {
            int k=std::countr_zero(a);
            seq[0].insert({int(x)+k%8,int(y)+k/8});
        }
    });
    for(unsigned i=0;i<end;++i) seq.push_back(step(seq.back()));
    unsigned cap=unsigned(jump.capacity(f.d+1));
    for(unsigned t:{0u,1u,q,cap,cap-1,cap/2+1,2u,cap/2,cap}) {
        if(t>end) continue;
        auto g=jump.advance(f,t);
        check(jump,g,seq[t]);
        check(jump,jump.reduce(g),seq[t]);
    }
    bool rejected=false;
    try {jump.advance(f,Bits(cap)+1);} catch(const std::logic_error&) {rejected=true;}
    ensure(rejected,"excessive duration accepted");
    std::mt19937_64 gen(1099);
    for(unsigned j=0;j<2;++j) {
        Frame g=jump.reduce(f);
        for(unsigned t=0;t<end;) {
            auto lim=std::min<Bits>(end-t,jump.capacity(g.d+1));
            unsigned dt=j ? 1+gen()%lim : lim;
            g=jump.reduce(jump.advance(g,dt));
            t+=dt;
            check(jump,g,seq[t]);
        }
        for(unsigned i=0;i<4;++i) {
            Frame g0=jump.advance(f,1);
            check(jump,g0,seq[1]);
        }
    }
}
int main() {
    std::mt19937_64 gen(353);
    for(unsigned side=2;side<=maxSide;++side) {
        test(side,side/2,seed(gen()&gen()),std::max(24u,side));
        test(side,1+gen()%(side/2),seed(gen()&gen()),std::max(24u,side));
    }
    // A glider reflected into each corner leaves the initial square.
    for(unsigned k=0;k<4;++k) {
        Bits bits=0;
        for(auto [x,y]:Board{{1,0},{2,1},{0,2},{1,2},{2,2}}) {
            int i=(k&1)?5+x:2-x, j=(k&2)?5+y:2-y;
            bits|=Bits(1)<<(i+8*j);
        }
        test(5,2,seed(bits),400);
    }
    test(2,1,seed(0),32);
    for(unsigned k=0;k<8;++k) {
        Cells s;
        for(int j=0;j<16;++j) s.nodes.push_back({{},gen()&gen(),3});
        for(Id j=1;j<=16;j+=4) s.nodes.push_back({{j,j+1,j+2,j+3},0,4});
        s.nodes.push_back({{17,18,19,20},0,5});
        test(k+2,(k+2)/2,s,95);
    }
    std::cout<<"PASS "<<checks<<" complete recursive jumps against scalar evolution\n";
}
