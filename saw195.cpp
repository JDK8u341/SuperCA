// g++ -std=c++20 -O3 -pthread -static saw195.cpp -o saw195.exe
#include "saw195.hpp"

namespace {
using namespace life64;

void expect(bool ok, const std::string& why) {
    if(!ok) throw std::runtime_error("test failed: "+why);
}

// Independent scalar B3/S23 check on a small viewport with a one-cell halo.
// This also exercises inverse lookups near a very distant train boundary.
void localStep(const Saw195& w,U t,Wide x,Wide y) {
    constexpr int width=48,height=50;
    auto f=w[t],next=w[t+1];
    auto b=f.render(x-1,y-1,width+2,height+2);
    auto c=next.render(x,y,width,height);
    for(int j=0;j<height;++j) for(int i=0;i<width;++i) {
        int n=0;
        for(int dy=0;dy<3;++dy) for(int dx=0;dx<3;++dx)
            if(dy!=1 || dx!=1) n+=b[j+dy][i+dx]=='O';
        bool live=b[j+1][i+1]=='O',actual=c[j][i]=='O';
        bool rule=n==3 || (n==2 && live);
        if(rule!=actual || live!=f.at(x+i,y+j) || actual!=next.at(x+i,y+j))
            throw std::runtime_error("local step mismatch at t="+std::to_string(t)
                    +" x="+decimal(x+i)+" y="+decimal(y+j));
    }
}

void selftest(const Saw195& w,Board b) {
    auto damaged=unpack(b);
    damaged.front()={0,0};
    bool rejected=false;
    try { (void)Saw195::compile(pack(damaged)); }
    catch(const std::runtime_error&) { rejected=true; }
    expect(rejected,"changed fixture");
    Stepper sim;
    std::vector<int> hits;
    int boards=0,windows=0;
    constexpr int last=556500;
    for(int t=0;t<=last;++t) {
        auto f=w[t];
        bool pulse=at(b,{19,59});
        if(pulse) hits.push_back(t);
        if(f.population()!=population(b) || f.at(19,59)!=pulse)
            throw std::runtime_error("population or pulse mismatch at "+std::to_string(t));
        // Every phase of every template, the second reset, plus samples
        // throughout the long return. Check coordinates and multiplicities.
        if(t<=27000 || t%997==0 || t>=551900) {
            std::vector<Pt> v;
            v.reserve(std::size_t(f.population()));
            f.forEach([&](Wide x,Wide y) {
                if(x!=int(x) || y!=int(y)) throw std::runtime_error("coordinate overflow");
                v.push_back({int(x),int(y)});
            });
            if(Wide(v.size())!=f.population() || pack(v)!=b)
                throw std::runtime_error("whole board mismatch at "+std::to_string(t));
            if(t%113==0)
                for(Pt p:v) expect(f.at(p.x,p.y),"missing live cell");
            ++boards;
        }
        if(t<last) sim.step(b);
    }
    expect(hits==std::vector<int>{4534,556294},"first two pulses");
    std::cout<<"direct_generations="<<last+1<<" full_boards="<<boards
             <<" pulse_times="<<hits[0]<<","<<hits[1]<<"\n";

    int pulses=0;
    auto scan=[&](Wide t) {
        if(t<0 || t>=Wide(UINT64_MAX)) return;
        auto f=w[U(t)];
        Wide ship=t/5,front=Wide(f.repetitions())*30;
        for(auto offset : {Wide(0),ship,front,front+30,front/2}) {
            localStep(w,U(t),-offset-12,offset+28);
            ++windows;
        }
    };
    for(Wide r=0;r<=Wide(UINT64_MAX);r=Saw195::nextReset(r)) {
        expect(w[U(r)].population()==195,"reset population");
        if(r) {
            for(int i=-27;i<=-25;++i)
                expect(w[U(r+i)].at(19,59)==(i==-26),"isolated pulse");
            ++pulses;
        }
        const Wide h=r/30;
        for(Wide event : {r,5*r,5*r+360,5*r+360+3480,
                          5*r+360+3480*(h/2),121*r+360,Saw195::nextReset(r)-26}) {
            if(event>=Saw195::nextReset(r)) continue;
            for(int dt:{-1,0,1,119}) scan(event+dt);
        }
    }
    std::mt19937_64 random(195);
    for(int i=0;i<50;++i) scan(random());
    scan(Wide(UINT64_MAX)-1);
    auto f=w[UINT64_MAX];
    expect(pulses==8 && !f.at(19,59),"u64 pulse count");
    expect(!f.at(Wide(1)<<120,-(Wide(1)<<120)),"outside light cone");
    expect(f.population()==554109522525848615LL,"u64 end population");
    std::cout<<"local_step_windows="<<windows<<" u64_pulses="<<pulses
             <<" index_bytes="<<w.indexBytes()<<"\n"
             <<"pop(UINT64_MAX)="<<decimal(f.population())<<"\nPASS\n";
}

int run(int argc,char** argv) {
    if(argc<3) {
        std::cerr<<"saw195 selftest FILE\nsaw195 info FILE T [T ...]\n"
                   "saw195 at FILE T X Y\nsaw195 dump FILE T\n"
                   "saw195 view FILE T X Y W H\n";
        return 2;
    }
    const std::string cmd=argv[1];
    const Board b=readSoup(argv[2]);
    const auto w=Saw195::compile(b);
    if(cmd=="selftest" && argc==3) selftest(w,b);
    else if(cmd=="info" && argc>=4) {
        for(int i=3;i<argc;++i) {
            U t=number(argv[i]);
            auto f=w[t];
            std::cout<<t<<" population="<<decimal(f.population())
                     <<" probe(19,59)="<<f.at(19,59)<<" last_reset="<<decimal(w.resetAt(t))
                     <<" pairs_in_train="<<f.repetitions()<<"\n";
        }
    } else if(cmd=="at" && argc==6) {
        std::cout<<w[number(argv[3])].at(coordinate(argv[4]),coordinate(argv[5]))<<"\n";
    } else if(cmd=="dump" && argc==4) {
        w[number(argv[3])].dump(std::cout);
    } else if(cmd=="view" && argc==8) {
        int width=bounded(argv[6],65536,1),height=bounded(argv[7],65536,1);
        if(I(width)*height>67108864) throw std::length_error("window over 64 Mi cells");
        for(const auto& row:w[number(argv[3])].render(coordinate(argv[4]),coordinate(argv[5]),width,height))
            std::cout<<row<<"\n";
    } else throw std::invalid_argument("invalid command or argument count");
    return 0;
}
}
int main(int argc,char** argv) try {
    return run(argc,argv);
} catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
