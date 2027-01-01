#include "../quad/bitplane.hpp"
#include <iostream>
#include <random>

using namespace superca::quad;

int main() {
    for(unsigned z=0;z<512;++z) {
        auto get=[z](unsigned i) {return Bits((z>>i)&1);};
        auto group=[&](unsigned i) {
            unsigned n=get(i)+get(i+1)+get(i+2);
            return Triple{n&1,n>>1};
        };
        int n=std::popcount(z)-int(get(4));
        bool expect=n==3 || (get(4) && n==2);
        ensure((combine(group(0),group(3),group(6),get(4))&1)==expect,"wrong rule");
    }
    std::mt19937_64 random(1259);
    unsigned cases=0;
    for(unsigned b=2;b<=maxSide;++b) {
        Kernel kernel(b);
        unsigned w=2*b;
        Raster src[4],out(kernel.words);
        for(auto& r:src) r.resize(kernel.words);
        std::array<RowData,4> input{src[0],src[1],src[2],src[3]};
        for(unsigned trial=0;trial<6;++trial) {
            for(auto& r:src) std::fill(r.begin(),r.end(),0);
            std::vector<unsigned char> a(w*w),d(w*w);
            for(unsigned i=0;i<w;++i) for(unsigned j=0;j<w;++j) {
                if((random()>>60)>(trial%5)*3) continue;
                a[i*w+j]=1;
                auto& r=src[2*(i/b)+j/b];
                r[(i%b)*kernel.cols+(j%b)/64]|=Bits(1)<<((j%b)&63);
            }
            unsigned off=trial<4 ? (b+(trial&1))/2 : random()%(b+1);
            unsigned margin=std::min(b-off,off);
            unsigned dt=trial<2 ? margin : trial==2 ? 0 : random()%(margin+1);
            kernel.evolve(input,off,dt,out.data());
            for(unsigned t=1;t<=dt;++t) {
                for(unsigned i=t;i<w-t;++i) for(unsigned j=t;j<w-t;++j) {
                    unsigned k=i*w+j;
                    int n=a[k-w-1]+a[k-w]+a[k-w+1]+a[k-1]+a[k+1]+a[k+w-1]+a[k+w]+a[k+w+1];
                    d[k]=n==3 || (n==2 && a[k]);
                }
                std::swap(a,d);
            }
            for(unsigned i=0;i<b;++i) for(unsigned j=0;j<64*kernel.cols;++j) {
                auto actual=(out[i*kernel.cols+j/64]>>(j&63))&1;
                ensure(actual==(j<b && a[(i+off)*w+j+off]),"wrong leaf for b="+std::to_string(b));
            }
            ++cases;
        }
        bool refused=false;
        try {kernel.evolve(input,0,1,out.data());} catch(const std::logic_error&) {refused=true;}
        ensure(refused,"insufficient margin accepted");
    }
    std::cout<<"PASS 512 neighborhoods, "<<cases<<" scalar leaf checks, all halo rejections\n";
}
