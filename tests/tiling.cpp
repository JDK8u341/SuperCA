#include "../quad/tiles.hpp"
#include <iostream>
#include <random>
#include <sstream>
using namespace superca::quad;

static Id synth(Cells& s,std::mt19937_64& gen,unsigned l) {
    CellNode n;
    n.log=l;
    if(l==3) n.bits=gen()&gen();
    else for(Id& id:n.child) {
        if(gen()%5!=0) id=synth(s,gen,l-1);
    }
    s.nodes.push_back(n);
    return s.root();
}

int main() {
    std::mt19937_64 gen(1487);
    unsigned checks=0;
    for(unsigned l=3;l<=8;++l) {
        Cells s;
        synth(s,gen,l);
        for(unsigned b=2;b<=maxSide;++b) {
            Pool p(b,16ull<<20);
            Frame frame=Import(p,s).read();
            Picture pic(p);
            ensure(pic.equals(frame,s),"rectangular retile disagreement");
            ensure(frame==Import(p,s).read(),"unstable canonical id");
            ensure(!pic.at(frame,INT64_MIN,0) && !pic.at(frame,INT64_MAX,0),"bounds");
            ++checks;
        }
    }
    // A compressed uniform world must stay compressed.
    std::stringstream file;
    file<<"[M2]\n********$********$********$********$********$********$********$********$\n";
    for(unsigned i=4;i<=62;++i) {
        file<<i;
        for(int j=0;j<4;++j) file<<" "<<i-3;
        file<<"\n";
    }
    auto s=Cells::read(file);
    Pool p(8,4ull<<20);
    auto f=Import(p,s).read();
    ensure(Picture(p).population(f)==Count(1)<<124,"lost population bits");
    ensure(Picture(p).at(f,(Coord(1)<<61)-1,Coord(1)<<61),"right bottom corner");
    for(unsigned i=0;i<=f.d;++i) ensure(p.count(i)==2,"lost M2 sharing");
    // Force all probes to begin in a single slot.
    Table t;
    Budget mem(1u<<20);
    for(Id j=1;j<500;++j) {
        t.prepare(mem,j,[](Id){return 7;});
        t.slot(7,[j](Id i){return i==j;})=j;
    }
    for(Id j=1;j<500;++j)
        ensure(t.slot(7,[j](Id i){return i==j;})==j,"hash collision merged distinct keys");
    bool refused=false;
    try {Pool q(8,1u<<15);Import(q,s).read();} catch(const std::length_error&) {refused=true;}
    ensure(refused,"unchecked budget");
    std::cout<<"PASS "<<checks<<" retilings, 2^124 live cells, exact collision and budget tests\n";
}
