// Optional scheduling heuristics. These estimates never justify a
// transition or a cycle. Changing them may only change time and space use.
#pragma once
#include "bitplane.hpp"
#include <random>

namespace superca::quad {

struct Plan {
    unsigned tile,step;
};
struct Point {Coord x,y;};

// Draw uniform ranks among live cells without flattening the input DAG.
class Sample {
    const Cells& file;
    std::vector<Count> mass;
    std::mt19937_64 gen{1};
public:
    explicit Sample(const Cells& input):file(input),mass(input.nodes.size()) {
        for(Id i=1;i<input.nodes.size();++i) {
            auto a=input.nodes[i];
            if(a.log==3) mass[i]=std::popcount(a.bits);
            else for(Id c:a.child) mass[i]+=mass[c];
        }
    }
    Count count() const {return mass.back();}
    Point point() {
        if(!count()) throw std::logic_error("empty sample space");
        Count draw=Count(gen())<<64;
        draw|=gen();
        draw%=count();
        Id id=file.root();
        Coord x=file.originX(),y=file.originY();
        for(unsigned d=file.level();d>3;--d) {
            Coord h=Coord(1)<<(d-1);
            for(int j=0;j<4;++j) {
                Id p=file.nodes[id].child[j];
                if(draw<mass[p]) {
                    x+=(j%2)*h;y+=(j/2)*h;id=p;
                    break;
                }
                draw-=mass[p];
            }
        }
        Bits a=file.nodes[id].bits;
        for(;draw;--draw) a&=a-1;
        int z=std::countr_zero(a);
        return {x+z%8,y+z/8};
    }
    // Excess variance of coordinate residues. A sharp peak suggests
    // a spatial period, with its divisors providing compatible sizes.
    unsigned spatial() {
        constexpr unsigned samples=16384;
        std::vector<Point> points(samples);
        for(auto& p:points) p=point();
        double best=0.04;
        unsigned width=16;
        for(unsigned d=8;d<=2*maxSide;++d) {
            if(d>maxSide && d%2) continue;
            std::array<unsigned,2*maxSide> xs{},ys{};
            for(auto [x,y]:points) {
                ++xs[(x%d+d)%d];
                ++ys[(y%d+d)%d];
            }
            double sum=0;
            for(unsigned i=0;i<d;++i) sum+=double(xs[i])*xs[i]+double(ys[i])*ys[i];
            double score=sum*d/(double(samples)*samples)-2.0-2.0*(d-1)/samples;
            if(score>best) {
                best=score;
                width=d>maxSide ? d/2 : d;
            }
        }
        return width;
    }
    // Prefer long shifts with low Hamming distance on exact local runs.
    unsigned temporal(unsigned side) {
        if(!count()) return side/2;
        Kernel kernel(side);
        const unsigned cols=kernel.cols,words=kernel.words;
        Raster tiles[4],initial(words),out(words);
        std::array<RowData,4> in;
        for(int j=0;j<4;++j) {
            tiles[j].resize(words);
            in[j]=tiles[j];
        }
        std::vector<unsigned> errors(side/2+1,0);
        for(unsigned trial=0;trial<32;++trial) {
            for(auto& r:tiles) std::fill(r.begin(),r.end(),0);
            auto [x,y]=point();
            for(unsigned i=0;i<2*side;++i) for(unsigned j=0;j<2*side;++j)
                if(file.at(x+j-side,y+i-side)) {
                    auto& r=tiles[2*(i/side)+j/side];
                    r[(i%side)*cols+(j%side)/64]|=Bits(1)<<((j%side)%64);
                }
            kernel.evolve(in,side/2,0,initial.data());
            for(unsigned t=1;t<=side/2;++t) {
                kernel.evolve(in,side/2,t,out.data());
                for(unsigned j=0;j<words;++j) errors[t]+=std::popcount(initial[j]^out[j]);
            }
        }
        double best=std::numeric_limits<double>::max();
        unsigned q=1;
        for(unsigned t=1;t<=side/2;++t) {
            double score=(errors[t]+1.0)*(1.0+double(side)/(16*t));
            if(score<=best) {best=score;q=t;}
        }
        return q;
    }
};

inline Plan choose(const Cells& file,Plan request={}) {
    ensure(!request.tile || (request.tile>=2 && request.tile<=maxSide),"tile width out of range");
    if(request.tile && request.step) {
        ensure(request.step<=request.tile/2,"incompatible tile and step");
        return request;
    }
    Sample sample(file);
    unsigned b=request.tile;
    if(!b) {
        if(file.level()>46 || sample.count()>Count(1)<<40) b=16;
        else b=sample.count()<32768 ? 16 : sample.spatial();
    }
    unsigned q=request.step;
    if(!q) q=sample.count()<32768 ? b/2 : sample.temporal(b);
    ensure(q && q<=b/2,"incompatible tile and step");
    return {b,q};
}
} // namespace superca::quad
