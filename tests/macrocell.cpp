#include "../quad/macrocell.hpp"
#include <iostream>
#include <set>
#include <sstream>

using namespace superca::quad;
static Cells read(std::string s) {std::istringstream input(s);return Cells::read(input);}
int main() try {
    auto glider=read("[M2] (test)\r\n#R B3/S23\r\n#C opaque\r\n#G 18446744073709551616\r\n"
                     "$$$$$$$.*$\r\n..*$***$\r\n4 0 1 0 2\r\n");
    const auto info=glider.stats();
    ensure(info.population==5 && info.leaves==2 && info.box.left==0 && info.box.top==0 &&
           info.box.width()==3 && info.box.height()==3,"M2 dimensions or origin");
    std::set<std::pair<int,int>> cells;
    glider.blocks([&](Coord x,Coord y,Bits a) {
        for(;a;a&=a-1) {
            int i=std::countr_zero(a);
            cells.emplace(int(x)+i%8,int(y)+i/8);
        }
    });
    ensure(cells==std::set<std::pair<int,int>>{{1,0},{2,1},{0,2},{1,2},{2,2}},"M2 order");
    for(int y=-20;y<21;++y) for(int x=-20;x<21;++x)
        ensure(glider.at(x,y)==cells.contains({x,y}),"M2 point");
    ensure(!glider.at(INT64_MIN,INT64_MAX),"outside point");
    // A depth-62 DAG with 4^59 occurrences of the first corner.
    std::string large="[M2]\n*$\n";
    for(int l=4;l<=62;++l) {
        large+=std::to_string(l);
        for(int i=0;i<4;++i)large+=" "+std::to_string(l-3);
        large+="\n";
    }
    auto repeated=read(large);
    ensure(repeated.stats().population==(Count(1)<<118) && repeated.at(0,1),"shared subtrees");
    ensure(!read("[M2]\n4 0 0 0 0\n").stats().population,"zero");
    int errors=0;
    for(std::string s:{"","#R B36/S23\n*$","#R B3/S23:T8,8\n*$","$$$*$$$$$$",
        "........*","*****?","4 0 0 0 1","*$\n5 1 1 1 1","4 0 0 0 0 0",
        "4 0 0","4 1x 0 0 0","63 0 0 0 0","-1","3 0 0 0 0","#G -1\n*$"}) {
        try {(void)read("[M2]\n"+s);}
        catch(const std::runtime_error&) {++errors;continue;}
        throw std::runtime_error("accepted bad M2 "+s);
    }
    std::cout<<"PASS M2 origin, sharing, huge coordinates and "<<errors<<" bad files\n";
    return 0;
} catch(const std::exception& e) {std::cerr<<e.what()<<"\n";return 1;}
