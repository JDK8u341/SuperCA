// Integration tests. Only this test translation unit imports the old
// specialized solver. The compiler knows nothing about these fixtures.
#include "saw195.hpp"
using namespace life64;
namespace {
int boards=0,counts=0,windows=0,large=0;
void check(bool ok,const std::string& what) {
    if(!ok) throw std::runtime_error(what);
}
void whole(const Frame& f,const Board& b,U t) {
    std::vector<Pt> v;
    f.forEach([&](Wide x,Wide y){
        check(x==int(x) && y==int(y),"small coordinates");
        v.push_back({int(x),int(y)});
    });
    check(Wide(v.size())==f.population() && pack(v)==b,"board at "+std::to_string(t));
    ++boards;
}
void direct(const World& w,Board b,int last,int dense,int strideCheck,bool pulses=false) {
    Stepper sim;
    for(int t=0;t<=last;++t) {
        auto f=w[t];
        if(f.population()!=population(b)) throw std::runtime_error("population at "+std::to_string(t));
        if(pulses) {
            bool pulse=at(b,{19,59});
            check(f.at(19,59)==pulse && pulse==(t==4534 || t==556294),"pulse");
        }
        ++counts;
        if(t<=dense || t%strideCheck==0 || t>last-256 || t==w.checkpoint()) whole(f,b,t);
        if(t<last) sim.step(b);
    }
}

// Sample actual live positions, including the two ends of every stream.
// Check a whole neighborhood against the scalar rule, not the bit stepper.
void inspect(const World& w,U t,const Saw195* oracle=nullptr) {
    auto f=w[t];
    std::stringstream s;
    f.dump(s);
    int version,blocks;
    std::string word,count;
    s>>word>>version>>blocks>>count;
    check(word=="LIFE64" && version==1 && coordinate(count)==f.population(),"dump header");
    Wide total=0;
    for(int b=0;b<blocks;++b) {
        U copies;
        int dx,dy,n;
        std::string x,y;
        s>>word>>x>>y>>copies>>dx>>dy>>n;
        check(word=="BLOCK" && n>0 && copies>0,"dump block");
        total+=Wide(n)*copies;
        for(int k=0;k<n;++k) {
            int px,py;
            s>>px>>py;
            check(bool(s),"truncated dump");
            for(U j:{U(0),copies/2,copies-1}) {
                Wide a=coordinate(x)+px+Wide(j)*dx,c=coordinate(y)+py+Wide(j)*dy;
                check(f.at(a,c),"far live point");
                if(oracle) check((*oracle)[t].at(a,c),"reference mismatch");
                if(k || t==UINT64_MAX) continue;
                const int side=15;
                auto halo=f.render(a-8,c-8,side+2,side+2);
                auto after=w[t+1].render(a-7,c-7,side,side);
                for(int row=0;row<side;++row) for(int col=0;col<side;++col) {
                    int neighbors=0;
                    for(int u=0;u<3;++u) for(int v=0;v<3;++v)
                        if(u!=1 || v!=1) neighbors+=halo[row+u][col+v]=='O';
                    bool next=neighbors==3 || (neighbors==2 && halo[row+1][col+1]=='O');
                    check(next==(after[row][col]=='O'),"scalar edge at "+std::to_string(t));
                }
                ++windows;
                if(copies==1) break;
            }
        }
    }
    check(total==f.population() && !(s>>word),"dump count");
    ++large;
}
void edges(const World& w,const Saw195* oracle=nullptr) {
    const auto& m=*w.program();
    Wide start=w.checkpoint(),span=m.firstTicks,n=m.rise;
    while(start<=Wide(UINT64_MAX)) {
        Wide loops=m.loops+(n-m.rise)/m.loss;
        Wide a=n+m.lead;
        for(Wide boundary:{Wide(0),n,n+m.split,a,a+m.loop,a+loops/2*m.loop,
                           a+loops*m.loop,span}) {
            Wide t=start+boundary*m.p;
            if(t>0 && t<=Wide(UINT64_MAX)) inspect(w,U(t-1),oracle);
        }
        start+=span*m.p;
        n+=span*m.w/(m.g-m.w);
        span*=m.factor;
    }
    inspect(w,UINT64_MAX-1,oracle);
    inspect(w,UINT64_MAX,oracle);
    std::mt19937_64 rng(92);
    for(int i=0;i<100;++i) inspect(w,rng(),oracle);
}
Board transform(Board b,int id) {
    auto ps=unpack(b);
    for(auto& p:ps) {
        if(id&1) std::swap(p.x,p.y);
        if(id&2) p.x=-p.x;
        if(id&4) p.y=-p.y;
    }
    int x=INT32_MAX,y=INT32_MAX;
    for(auto p:ps) {x=std::min(x,p.x); y=std::min(y,p.y);}
    for(auto& p:ps) p=p-Pt{x-1,y-1};
    for(auto p:ps) check(p.x<64 && p.y<64,"fixture outside 64");
    return pack(ps);
}
void replayTests(const Board& b,const World& w) {
    std::stringstream proof;
    w.program()->write(proof,w.checkpoint());
    auto copy=replay(b,proof);
    check(copy.description()==w.description(),"proof equation");
    std::mt19937_64 rng(81);
    for(int i=0;i<100;++i) {
        auto t=rng();
        std::ostringstream a,c;
        copy[t].dump(a); w[t].dump(c);
        check(a.str()==c.str(),"replayed frames");
    }
    auto reject=[&](std::string text) {
        std::istringstream in(text);
        try { (void)replay(b,in); }
        catch(const std::runtime_error&) { return; }
        throw std::runtime_error("corrupt certificate accepted");
    };
    auto s=proof.str();
    auto changed=s;
    changed[changed.find("factor=")+7]='9';
    reject(changed);
    changed=s;
    auto pos=s.find('\n');
    changed.replace(s.rfind(' ',pos)+1,pos-s.rfind(' ',pos)-1,"1");
    reject(changed);
    reject("SCG1 0 0 0 -1 10 1 1 1 1\ninvalid\n");
}
void jumpTests() {
    // Compare the binary decomposition with one step at a time, immediately
    // before, on and after round starts. Exercise non-example gains too.
    for(I gain:{I(1),I(2),I(3),I(46),I(120),I(9999),I(1638400)}) {
        Big prev,now;
        for(int i=0;i<160;++i) {
            if(i>0) check(recurrence::skip(now-1,gain)==prev,"skip before return");
            check(recurrence::skip(now,gain)==now,"skip at return");
            if(i>0) check(recurrence::skip(now+1,gain)==now,"skip after return");
            prev=now;
            now+=1+now*gain;
        }
    }
    std::cout<<"PASS geometric strides"<<std::endl;
}

void saw(const Board& b) {
    auto w=compile(b);
    check(w.program() && w.program()->factor==121,"first geometric certificate");
    std::cout<<w.description()<<" bytes="<<w.indexBytes()<<std::endl;
    replayTests(b,w);
    direct(w,b,556500,26000,541,true);
    auto old=Saw195::compile(b);
    edges(w,&old);
    std::mt19937_64 rng(747);
    for(int i=0;i<100000;++i) {
        U t=rng();
        check(w[t].population()==old[t].population(),"random-time population");
    }
    for(int k=0;k<8;++k) {
        auto variant=transform(recurrence::evolve(b,k%4),k);
        auto a=compile(variant,5200);
        check(a.program() && a.program()->factor==121,"orientation/phase "+std::to_string(k));
        direct(a,variant,24000,0,563);
        for(int i=0;i<100;++i) {
            U t=rng()>>1;
            check(a[t].population()==old[t+k%4].population(),"transformed population");
        }
    }
    // Change the population and add an independent oscillator to the core.
    auto modified=recurrence::join(b,pack({{59,56},{60,56},{61,56}}));
    auto other=compile(modified,5200);
    check(other.program() && other[UINT64_MAX].population()==old[UINT64_MAX].population()+3,
          "additional oscillator");
    direct(other,modified,24500,0,499);
    auto early=compile(b,1000);
    check(!early.certified() && early.covers(1000) && !early.covers(1001),"incomplete search");
    bool unknown=false;
    try { (void)early[UINT64_MAX]; } catch(const Unknown&) {unknown=true;}
    check(unknown,"unknown extrapolation");
    const auto budget=w.indexBytes();
    auto tight=compile(b,4608,budget);
    check(tight.certified() && tight.indexBytes()<=budget,"exact budget");
    auto shortfall=compile(b,4608,budget-1);
    check(shortfall.indexBytes()<budget && !shortfall.certified(),"budget shortfall");
    std::cout<<"PASS 8 orientations with shifts and rephasing, oscillator, 100000 time probes, budgets"<<std::endl;
}
void second() {
    auto b=readPattern("saw201.txt");
    auto w=compile(b);
    check(w.program() && w.program()->factor==47,"second geometric certificate");
    std::cout<<w.description()<<" bytes="<<w.indexBytes()<<std::endl;
    replayTests(b,w);
    direct(w,b,90000,21500,257);
    edges(w);
    for(Wide r=0;r<=Wide(UINT64_MAX);r=47*r+1840)
        check(w[U(r)].population()==201,"second minimum");
}
void trains() {
    auto b=readSoup("twin-guns64.txt");
    auto w=compile(b,0);
    check(w.streamCount()==2 && w[UINT64_MAX].population()==6148914691236517284ULL,
          "two independent streams");
    direct(w,b,50000,360,797);
    inspect(w,UINT64_MAX-1); inspect(w,UINT64_MAX);
    // Add a block on a future glider path, away from the original components.
    auto shifted=recurrence::shift(b,{256,256});
    auto later=recurrence::evolve(shifted,600);
    auto far=unpack(later).front();
    auto obstructed=recurrence::join(shifted,pack({far,far+Pt{1,0},far+Pt{0,1},far+Pt{1,1}}));
    auto unsafe=compile(obstructed,0);
    check(!unsafe.certified(),"accepted a future collision");
    check(population(recurrence::evolve(obstructed,625))!=w[625].population()+4,
          "fixture did not collide");
    std::cout<<"PASS two streams and delayed collision"<<std::endl;
}
}
int main() try {
    jumpTests();
    saw(readSoup("saw195-64.txt"));
    second();
    trains();
    std::cout<<"PASS direct="<<counts<<" full_boards="<<boards<<" scalar_windows="<<windows
             <<" dump_checks="<<large<<"\n";
} catch(const std::exception& e) {
    std::cerr<<"FAIL "<<e.what()<<"\n"; return 1;
}
