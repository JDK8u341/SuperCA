#include "../quad/certificate.hpp"
#include <iostream>
#include <sstream>
using namespace superca::quad;

static void check(Bits cells,unsigned width,unsigned stride,const Big& t) {
    Cells seed;
    seed.nodes.push_back({{},cells,3});
    Orbit orbit(seed,{width,stride},64ull<<20);
    auto state=orbit.query(t);
    Recorder rec(orbit,state);
    std::ostringstream out;
    auto n=rec.write(out);
    std::string data=out.str();
    ensure(data.size()==n && data.starts_with("SCQ1"),"certificate header");
    auto get=[&](unsigned i) {
        Id a=0;
        for(int k=3;k>=0;--k) a=(a<<8)|static_cast<unsigned char>(data.at(i+k));
        return a;
    };
    ensure(get(4)==width && get(8)==stride,"certificate schedule");
    ensure(get(40)==state.frame.d && get(44)==state.frame.id,"wrong final snapshot");
    ensure(bool(get(68))==state.skipped,"cycle path mismatch");
    std::size_t facts=0,size=80+8*get(12)+24*(get(64)+get(68)+get(72));
    size+=std::size_t(get(76))*width*((width+63)/64)*8;
    for(unsigned j=0;j<get(12);++j) {
        size+=std::size_t(get(80+8*j))*16+std::size_t(get(84+8*j))*(j?68:16);
        facts+=get(84+8*j);
    }
    ensure(size==n && facts==rec.facts(),"certificate tables");
}
int main() {
    for(unsigned b:{2,3,4,5,11,27,31,32,33,63,64,65,83,127,128}) {
        check(0,b,1,0);
        check(0x070402,b,b/2,513);
        check(7,b,b/2,Big::time("100000000000000000000000000000000000037"));
        check(0x0101,b,1,Big::time("18446744073709551616"));
    }
    std::cout<<"PASS 60 SCQ1 layouts, including odd tiles, transients and loops\n";
}
