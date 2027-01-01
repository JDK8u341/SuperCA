// A square of b by b bits is the smallest tile. Leaf transitions
// take four such tiles and return a square inside their light cone.
#pragma once
#include "macrocell.hpp"
#include <span>

namespace superca::quad {
constexpr unsigned maxSide=128;
using RowData=std::span<const Bits>;
using Raster=std::vector<Bits>;
inline Bits maskBelow(unsigned n) {return n==64 ? ~Bits(0) : (Bits(1)<<n)-1;}
inline Bits extract(const Bits* row,unsigned cols,unsigned x) {
    unsigned i=x>>6,k=x&63;
    return (row[i]>>k) | (k && i+1<cols ? row[i+1]<<(64-k) : 0);
}
inline void setBits(Bits* row,unsigned cols,unsigned x,Bits a) {
    unsigned i=x>>6,k=x&63;
    row[i]|=a<<k;
    if(k && i+1<cols) row[i+1]|=a>>(64-k);
}
inline Bits majority(Bits a,Bits b,Bits c) {return (a&b) | ((a^b)&c);}

// Total in the 3x3 patch (including the center) is 3, or 4 at a
// previously live cell. The carry past the 4-bit can only occur for
// totals 8 and 9, whose low three bits cannot match either condition.
struct Triple {Bits one,two;};
inline Bits combine(Triple u,Triple v,Triple w,Bits center) {
    Bits ones=u.one^v.one^w.one;
    Bits carry=majority(u.one,v.one,w.one);
    Bits high=u.two^v.two^w.two;
    Bits twos=high^carry;
    Bits fours=majority(u.two,v.two,w.two)^(high&carry);
    return (ones&twos&~fours) | (~ones&~twos&fours&center);
}

class Kernel {
    static constexpr unsigned limit=(2*maxSide+63)/64;
    std::array<Bits,2*maxSide*limit> scratch[2];
    template<unsigned W> static void advance(const Bits* src,Bits* dst,unsigned begin,unsigned end) {
        auto read=[](const Bits* row,unsigned j) {
            Bits a=row[j];
            Bits b=(a<<1) | (j ? row[j-1]>>63 : 0);
            Bits c=(a>>1) | (j+1<W ? row[j+1]<<63 : 0);
            return Triple{a^b^c,majority(a,b,c)};
        };
        for(unsigned j=0;j<W;++j) {
            auto a=read(src+(begin-1)*W,j),b=read(src+begin*W,j);
            for(unsigned i=begin;i<end;++i) {
                auto c=read(src+(i+1)*W,j);
                dst[i*W+j]=combine(a,b,c,src[i*W+j]);
                a=b;
                b=c;
            }
        }
    }
    template<unsigned W>
    void run(const std::array<RowData,4>& in,unsigned off,unsigned ticks,Bits* result) {
        auto src=scratch[0].data(),dst=scratch[1].data();
        for(unsigned i=0;i<2*b;++i) {
            auto row=src+i*W;
            unsigned q=i<b?0:2,r=i<b?i:i-b;
            std::fill_n(row,W,0);
            for(unsigned j=0;j<cols;++j) row[j]=in[q][r*cols+j];
            for(unsigned j=0;j<cols;++j) setBits(row,W,b+64*j,in[q+1][r*cols+j]);
        }
        for(unsigned t=1;t<=ticks;++t) {
            advance<W>(src,dst,t,2*b-t);
            std::swap(src,dst);
        }
        for(unsigned r=0;r<b;++r) {
            const auto row=src+(off+r)*W;
            for(unsigned j=0;j<cols;++j) result[r*cols+j]=extract(row,W,off+j*64);
            result[(r+1)*cols-1]&=tail;
        }
    }
public:
    const unsigned b,cols,words;
    const Bits tail;
    explicit Kernel(unsigned side):b(side),cols((b+63)/64),words(b*cols),
        tail(maskBelow(1+((b-1)&63))) {
        ensure(2<=side && side<=maxSide,"unsupported leaf size");
    }
    void evolve(const std::array<RowData,4>& in,unsigned off,unsigned ticks,Bits* result) {
        if(off>b || ticks>std::min(off,b-off)) throw std::logic_error("unavailable leaf halo");
        switch((2*b+63)/64) {
            case 1: return run<1>(in,off,ticks,result);
            case 2: return run<2>(in,off,ticks,result);
            case 3: return run<3>(in,off,ticks,result);
            case 4: return run<4>(in,off,ticks,result);
            default: throw std::logic_error("leaf width");
        }
    }
};
} // namespace superca::quad
