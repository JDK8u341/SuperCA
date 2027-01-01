#include "../quad/orbit.hpp"
#include <iostream>
#include <sstream>
using namespace superca::quad;

static void oscillator(unsigned depth,Plan plan) {
    Cells s;
    s.nodes.push_back({{},Bits(7)<<(8*3+2),3});
    for(unsigned k=0;k<depth;++k) {
        Id i=s.root();
        s.nodes.push_back({{i,i,i,i},0,4+k});
    }
    auto q=choose(s,plan);
    Orbit machine(s,q,48ull<<20);
    auto& p=machine.engine.pool;
    auto x=s.originX(),y=s.originY();
    for(auto n:{Big::time("18446744073709551617"),Big(0),Big(31),Big(4),
                Big::time("1"+std::string(100000,'0')),Big(1)}) {
        auto a=machine.query(n);
        Picture pic(p);
        ensure(pic.population(a.frame)==(Count(3)<<(2*depth)),"orbit mass");
        ensure(pic.at(a.frame,x+3,y+3),"center");
        ensure(pic.at(a.frame,x+2,y+3)==(n%2==0),"horizontal");
        ensure(pic.at(a.frame,x+3,y+2)==(n%2==1),"vertical");
        ensure(a.time%2==Count(n%2),"wrong phase");
    }
    ensure(machine.cycle && machine.period()%2==0,"missed whole-board cycle");
}
int main() {
    for(auto plan:std::array<Plan,5>{{{2,1},{5,1},{23,7},{64,32},{127,53}}}) oscillator(0,plan);
    oscillator(7,{});
    oscillator(22,{});
    // Uniform rank sampling and scheduling ignore all comments, even
    // those giving a misleading phase or dimensions.
    std::istringstream input("[M2]\n#C size 1 1 period 1\n#G 802\n*$\n");
    auto file=Cells::read(input);
    Orbit o(file,choose(file),16ull<<20);
    auto a=o.query(Big::time("9"+std::string(50000,'7')));
    ensure(a.skipped && !a.frame.id && o.onset()>0,"missed transient");
    ensure(o.query(0).frame.id!=0,"lost initial state");
    Count n=(Count(1)<<90)+17;
    ensure(residue(Big(n)*Big::time("1"+std::string(800,'0'))+Big(n-7),n)==n-7,
           "wide period residue");
    bool refused=false;
    try {o.query(-1);} catch(const std::invalid_argument&) {refused=true;}
    ensure(refused,"negative time");
    std::cout<<"PASS arbitrary-time queries, transient, adaptive and forced schedules\n";
}
