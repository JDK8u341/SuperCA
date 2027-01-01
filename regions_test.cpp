// Independent integration checks for the 2D certificate engines.
// g++ -std=c++20 -O3 -pthread regions_test.cpp -o regions_test
// Run from the distribution root. --long also simulates 258048 steps.
#define LIFE64_NO_MAIN
#include "life64.cpp"
#include <unordered_map>
using namespace life64;
namespace {
using Clock=std::chrono::steady_clock;
constexpr U last=UINT64_MAX;
constexpr std::size_t budget=std::size_t(512)<<20;
struct Results {
    I populations=0,boards=0,dumps=0,scalar=0,windows=0,rule=0,extreme=0,mutants=0,rejected=0;
} checked;
void require(bool ok,const std::string& what) {if(!ok) throw std::runtime_error(what);}
std::mt19937_64 rng(63501057);
std::string contents(const std::string& name) {
    std::ifstream stream(name);
    require(bool(stream),"missing "+name);
    // A Windows-generated certificate may be read under Linux/WSL.
    // Canonicalize CRLF, preserving all other bytes and the final newline.
    std::string out,line;
    while(std::getline(stream,line)) {
        if(!stream.eof() && !line.empty() && line.back()=='\r') line.pop_back();
        out+=line;
        if(!stream.eof()) out+='\n';
    }
    require(stream.eof() && !stream.bad(),"failed to read "+name);
    return out;
}
std::string replaceOnce(std::string value,const std::string& x,const std::string& y) {
    auto i=value.find(x);
    require(i!=std::string::npos,"missing mutation site "+x);
    return value.replace(i,x.size(),y);
}
void reject(const Board& b,const std::string& value,int limit=250000,std::size_t cap=budget) {
    std::istringstream s(value);
    try { (void)replay(b,s,limit,cap); }
    catch(const std::runtime_error&) {++checked.rejected;return;}
    catch(const std::logic_error&) {++checked.rejected;return;}
    throw std::runtime_error("accepted mutant: "+value.substr(0,80));
}
std::string exportCert(const World& w) {
    std::ostringstream out;
    if(w.composite()) w.composite()->write(out);
    else if(w.band()) w.band()->write(out);
    else {require(w.area()!=nullptr,"expected area certificate");w.area()->write(out,w.checkpoint());}
    return out.str();
}

// Scalar step using independent 32-bit coordinate pairs and byte counts.
Board scalar(const Board& b) {
    auto addr=[](int x,int y) {return (U(std::uint32_t(x))<<32)|std::uint32_t(y);};
    std::unordered_map<U,unsigned> v;
    for(auto [x,y]:unpack(b)) {
        v[addr(x,y)]+=16;
        for(int i=-1;i<=1;++i) for(int j=-1;j<=1;++j)
            if(i||j) ++v[addr(x+i,y+j)];
    }
    std::vector<Pt> next;
    for(auto [q,n]:v) if(n==3 || n==18 || n==19)
        next.push_back({std::int32_t(q>>32),std::int32_t(q)});
    ++checked.scalar;
    return pack(next);
}

void whole(const Frame& f,const Board& truth,U t) {
    std::vector<Pt> out;
    f.forEach([&](Wide x,Wide y) {
        require(x==int(x) && y==int(y),"out of range enumeration");
        out.push_back({int(x),int(y)});
    });
    require(pack(out)==truth && Wide(out.size())==population(truth) &&
            f.population()==Wide(out.size()),"full set or multiplicity at "+std::to_string(t));
    for(const auto& q:out) if(!f.at(q.x,q.y)) throw std::runtime_error("point lookup");
    ++checked.boards;
}

void window(const Frame& f,Wide x,Wide y,int width,int height,const Board* ref=nullptr) {
    auto rows=f.render(x,y,width,height);
    require(rows.size()==std::size_t(height),"window height");
    int probes=0;
    for(int j=0;j<height;++j) {
        require(rows[j].size()==std::size_t(width),"window width");
        for(int i=0;i<width;++i) {
            bool bit=rows[j][i]=='O';
            if(!ref && !bit && I(width)*height>30000 && (i+13*j)%31!=0) continue;
            if(f.at(x+i,y+j)!=bit || (ref && at(*ref,{int(x+i),int(y+j)})!=bit))
                throw std::runtime_error("clipped viewport "+decimal(x+i)+","+decimal(y+j));
            ++probes;
        }
    }
    require(probes>0,"empty test window");
    ++checked.windows;
}

template<class F,class Z> void rule(const F& f,const F& g,Z x,Z y) {
    auto rows=f.render(x-6,y-6,13,13);
    auto after=g.render(x-5,y-5,11,11);
    for(int j=0;j<11;++j) for(int i=0;i<11;++i) {
        int n=0;
        for(int dy=0;dy<3;++dy) for(int dx=0;dx<3;++dx)
            if(dx!=1 || dy!=1) n+=rows[j+dy][i+dx]=='O';
        bool alive=n==3 || (n==2 && rows[j+1][i+1]=='O');
        require((after[j][i]=='O')==alive,"B3/S23 far window");
        ++checked.rule;
    }
}

// Decode LIFE64 2 independently, sample the extreme vertices of every term,
// and compare a full expansion with simulation whenever one is available.
void inspect(const World& w,U t,const Board* ref=nullptr,bool big=false) {
    auto f=w[t],next=w[t==last?t:t+1];
    require(!f.at(std::numeric_limits<Wide>::min(),0) &&
            !f.at(0,std::numeric_limits<Wide>::max()),"extreme coordinates");
    std::stringstream s;
    f.dump(s);
    std::string tag,pop;
    int version=0;
    std::size_t size=0;
    s>>tag>>version>>size>>pop;
    require(s && tag=="LIFE64" && version==2 && pop==decimal(f.population()),"v2 header");
    Wide total=0;
    std::vector<Pt> points;
    int triangles=0,largeWindow=0;
    for(std::size_t k=0;k<size;++k) {
        int d,ax,ay,bx,by;
        std::string xs,ys,ds;
        s>>tag>>d>>xs>>ys>>ax>>ay>>bx>>by>>ds;
        require(s && tag=="TILE" && 0<=d && d<=2,"v2 tile");
        Wide x=coordinate(xs),y=coordinate(ys),h=coordinate(ds);
        require(h>=0 && (d || !h) && (!d || ax || ay) &&
                (d<2 || I(ax)*by!=I(ay)*bx),"degenerate tile");
        if(d==2) {
            ++triangles;
            total+=h%2 ? (h+1)/2*(h+2) : (h+1)*((h+2)/2);
        } else total+=h+1;
        auto probe=[&](Wide i,Wide j) {
            Wide a=x+i*ax+j*bx,b=y+i*ay+j*by;
            if(!f.at(a,b)) throw std::runtime_error("missing tile vertex at "+std::to_string(t));
            ++checked.extreme;
            if(t!=last && k%(1+size/12)==0) rule(f,next,a,b);
            if(big && d==2 && !largeWindow && i==h && j==0) {
                window(f,a-391,b-171,823,413);
                ++largeWindow;
            }
        };
        probe(h,0);
        if(h) {probe(0,0);probe(h/2,d==2?h/2:0);}
        if(d==2) {
            probe(0,h);
            probe(h/3,h/3);
            if(h) {Wide i=Wide(rng())%h;probe(i,h-i);}
        }
        if(ref) {
            require(h<=f.population(),"term longer than reference");
            for(Wide j=0;j<=(d==2?h:0);++j) for(Wide i=0;i<=h-j;++i)
                points.push_back({int(x+i*ax+j*bx),int(y+i*ay+j*by)});
        }
    }
    require(!(s>>tag) && total==f.population() && (triangles>0 || w.composite()),"v2 weight or extra bytes");
    if(ref) require(pack(points)==*ref && Wide(points.size())==total,"v2 data/multiplicity");
    ++checked.dumps;
}

struct Case {
    std::string pattern,certificate,expected;
    int limit,horizon,base,period;
    bool longRun=false;
};

const Case dense={"spacefiller2-64.txt","spacefiller2.scr",
    "85070591730234616004194232410763690221",500,720,56,4};
const Case rectangle={"examples/rectangle.txt","rectangle.scr",
    "85070591730234616004194232410763690221",64,236,56,4};
const Case spark={"examples/spark.txt","spacefiller2.scr",
    "85070591730234616004194232410763690221",64,236,56,4};
const Case extra1={"examples/outside-1.txt","outside-1.scl",
    "85070591730234616004194232410763690226",500,312,56,4};
const Case extra4={"examples/outside-4.txt","outside-4.scl",
    "85070591730234616004194232410763690241",500,412,56,4};
const Case closeOne={"examples/close-glider.txt","close-glider.scp",
    "85070591730234616004194232410763690226",256,500,56,4};
const Case insideOne={"examples/inside-one.txt","inside-one.scp",
    "85070591730234616004194232410763690226",256,500,56,4};
const Case insideFour={"examples/inside-four.txt","inside-four.scp",
    "85070591730234616004194232410763690241",256,500,56,4};
const Case touching={"examples/contact.txt","contact.scj",
    "85070591730234616022640976484473241858",64,480,56,4};
const Case adjacent={"examples/contact-tight.txt","contact-tight.scj",
    "85070591730234616022640976484473241802",64,480,56,4};
const Case touchingFour={"examples/contact-four.txt","contact-four.scj",
    "85070591730234616022640976484473241873",64,480,56,4};
const Case passBy={"examples/pass-by.txt","pass-by.scj",
    "85070591730234616004194232410763690231",64,300,56,4};
const Case overtake={"examples/overtake.txt","overtake.scj",
    "85070591730234616004194232410763690238",64,300,56,4};
const Case variant={"examples/max131.txt","max131.scr",
    "85070591730234615985747488337054138527",500,400,56,4};
const Case moving={"examples/rake-breeder.txt","rake-breeder.scr",
    "708921597751955152967950848406099198",5000,2481,904,60};
const Case diverging={"examples/diverging.txt","diverging.scm",
    "1417843195503910305935901696812198396",2500,3500,904,60};
const Case crossed={"examples/crossed.txt","crossed.sct",
    "1417843195503910340677269702298520676",2050,3250,1688,180};
const Case fourWays={"examples/four-ways.txt","four-ways.sct",
    "1890457594005213787569692936398027568",2050,3250,1688,180};
const Case factory={"examples/p90-rake-factory.txt","p90-rake-factory.scr",
    "472614398501303446892423234099506892",5000,3264,1624,180};
const Case shortFactory={"examples/p90-rake-factory.txt","p90-rake-factory.scb",
    "472614398501303446892423234099506892",1080,3264,720,180};
const Case classic={"examples/breeder.txt","breeder.scb",
    "443075998594971973487273041770931469",10000,8641,1920,960};
const Case feedback={"examples/switch-engine-breeder.txt","switch-engine-breeder.scb",
    "236307199250651719244453244704799635",10000,11521,4320,1440};
const Case large={"examples/double-switch.txt","double-switch.scb",
    "810437869453857481331231791724850",250000,258048,129024,32256,true};

const Case channel={"examples/channel.txt","channel.scw",
    "66984717897822541072936789446989131",51000,76200,25400,12700,true};
const Case diagonal={"examples/diagonal.txt","diagonal.scf",
    "24112979515372639314405832813478624",85000,112896,56448,14112,true};

// Cross the word boundary, then use the first three exact observations
// at a fixed phase to predict the population a googol of periods later.
// Check the geometric representation independently of that prediction.
void inspectBigFrame(const World& w,const Big& t);
void inspectHuge(const World& w,bool isLong) {
    for(U t:{U(0),U(w.checkpoint()),last-1,last}) {
        auto f=w[t];
        auto g=w[Big(t)];
        require(g.population()==f.population() && g.groups()==f.groups(),"big frame at machine time");
        if(!isLong) {
            std::ostringstream x,y;
            f.dump(x);g.dump(y);
            require(x.str()==y.str(),"big frame serialization at machine time");
        }
    }
    Big n=Big::time("1"+std::string(100,'0'));
    int start=w.checkpoint()+w.period()-1;
    if(w.area() && w.area()->meeting) {
        auto& m=w.area()->meeting->spec;
        start+=(m.skip+m.span)*w.period();
    }
    Big a=w[start].population(),b=w[start+w.period()].population(),c=w[start+2*w.period()].population();
    Big t=start+n*w.period();
    require(w[t].population()==a+(b-a)*n+(c-2*b+a)*n*(n-1)/2,"big growth");
    inspectBigFrame(w,t);
}

void inspectBigFrame(const World& w,const Big& t) {
    auto f=w[t],next=w[t+1];
    require(!f.at(-t-1,0) && !f.at(0,t+4096),"huge dead cone");
    std::stringstream doc;
    f.dump(doc);
    std::size_t size=0;
    int version=0;
    std::string tag,pop;
    doc>>tag>>version>>size>>pop;
    require(doc && tag=="LIFE64" && version==2 && pop==decimal(f.population()),"big header");
    Big total=0;
    bool tested=false;
    for(std::size_t k=0;k<size;++k) {
        int d,ax,ay,bx,by;
        std::string xs,ys,ds;
        doc>>tag>>d>>xs>>ys>>ax>>ay>>bx>>by>>ds;
        require(doc && tag=="TILE" && 0<=d && d<=2,"big tile");
        auto h=Big::time(ds);
        total+=d==2?(h+1)*(h+2)/2:h+1;
        if(k%(1+size/32)==0 || (!tested && d==2)) {
            auto x=Big::parse(xs),y=Big::parse(ys);
            require(f.at(x,y) && f.at(x+h*ax,y+h*ay),"big edge");
            if(d==2) {
                require(f.at(x+h*bx,y+h*by),"big triangle");
                if(!tested) rule(f,next,x+h*ax,y+h*ay);
                tested=true;
            }
            if(k==0) rule(f,next,x,y);
        }
    }
    require(tested && !(doc>>tag) && total==f.population(),"big geometric count");
    ++checked.dumps;
}

void exercise(const Case& c) {
    auto begin=Clock::now();
    auto seconds=[&]() {return std::chrono::duration<double>(Clock::now()-begin).count();};
    std::cout<<"testing "<<c.certificate<<std::endl;
    auto b=readPattern(c.pattern);
    auto w=compile(b,c.limit);
    require(w.certified() && w.covers(last) && (w.area() || w.band()),"uncertified "+w.status());
    require(w.indexBytes()<=budget,"index over budget");
    require(w.period()==c.period && w.checkpoint()==c.base,"discovery "+w.description());
    require(exportCert(w)==contents("certificates/"+c.certificate),"certificate reproducibility");
    require(decimal(w[last].population())==c.expected,"t=max");
    inspectHuge(w,c.longRun);
    if(c.certificate==feedback.certificate)
        require(w.band() && w.band()->refinements>0,"lost feedback test");
    if(c.longRun) require(w.band() && w.band()->history.spacing>1,"missing checkpoint thinning");
    std::cout<<w.description()<<" bytes="<<w.indexBytes()<<" built_s="<<seconds()<<std::endl;
    if(!c.longRun) {
        std::istringstream ser(exportCert(w));
        auto again=replay(b,ser,c.limit);
        require(exportCert(again)==exportCert(w) && again[last].population()==w[last].population(),
                "replay");
        reject(b,exportCert(w)+" extra\n",c.limit);
        reject(b,exportCert(w),c.base-1);
    }
    Stepper sim;
    for(int t=0;t<=c.horizon;++t) {
        auto f=w[t];
        if(f.population()!=population(b)) throw std::runtime_error("wrong p(t), t="+std::to_string(t));
        ++checked.populations;
        bool checkpoint=t==c.base || t==c.base+c.period || t==c.base+2*c.period ||
                        t==c.base+3*c.period || t==c.horizon;
        if(t<6 || t==c.base/2 || (t>=c.base-2 && t<c.base+4) || t==c.base+c.period-1 ||
           t==c.base+c.period+1 || checkpoint || t%(c.longRun?15191:137)==0)
            whole(f,b,t);
        if(checkpoint) inspect(w,t,&b);
        if(t==c.base-1 || t==c.base+1 || t==c.horizon)
            window(f,-83,-73,398,256,&b);
        if(t==c.horizon) break;
        if(t<(c.period<=4?124:12)) {
            auto ref=scalar(b);
            sim.step(b);
            require(ref==b,"independent scalar rule, t="+std::to_string(t));
        } else sim.step(b);
        if(c.longRun && ((t+1)%c.period==0)) std::cout<<"direct "<<t+1<<" seconds="<<seconds()<<std::endl;
    }
    U wrap=last-(last-w.checkpoint())%w.period();
    for(U t:{wrap-1,wrap,last-1,last}) inspect(w,t,nullptr,t==last-1);
    for(int i=0;i<(c.longRun?3:6);++i) inspect(w,rng());
    std::cout<<"OK "<<c.certificate<<" seconds="<<seconds()<<std::endl;
}

struct Symmetry {
    int id;
    Wide x=0,y=0;
    std::pair<Wide,Wide> map(Wide a,Wide b) const {
        if(id&1) std::swap(a,b);
        if(id&2) a=-a;
        if(id&4) b=-b;
        return {a+x,b+y};
    }
    Board apply(const Board& b,bool spark) {
        auto pts=unpack(b);
        for(auto& q:pts) {
            auto [a,c]=map(q.x,q.y);
            q={int(a),int(c)};
        }
        int xmin=INT32_MAX,ymin=INT32_MAX;
        for(Pt q:pts) {xmin=std::min(xmin,q.x);ymin=std::min(ymin,q.y);}
        x=7+int(rng()%57)-xmin; y=7+int(rng()%81)-ymin;
        for(Pt& q:pts) q=q+Pt{int(x),int(y)};
        if(spark) pts.push_back({0,0});
        return pack(pts);
    }
};

void symmetry(const Case& c,int kinds) {
    auto base=readPattern(c.pattern);
    auto ref=compile(base,c.limit);
    for(int i=0;i<kinds;++i) {
        Symmetry m{i%8};
        auto b=base;
        Stepper sim;
        int pre=i/8==0?0:int(rng()%16);
        for(int j=0;j<pre;++j) sim.step(b);
        auto alt=m.apply(b,(i&1)!=0);
        auto other=compile(alt,c.limit);
        if(!other.certified() || (!other.area() && !other.band()))
            throw std::runtime_error(c.certificate+" failed symmetry "+std::to_string(i)+
                                     " pre="+std::to_string(pre));
        for(U t:{U(1),U(59),U(1357),U(1000000),rng(),last-U(pre)}) {
            auto f=ref[t+pre],g=other[t];
            require(f.population()==g.population(),"symmetry/pop");
            for(int j=0;j<100;++j) {
                Wide x=int(rng()%840)-200,y=int(rng()%840)-200;
                auto [a,d]=m.map(x,y);
                require(f.at(x,y)==g.at(a,d),"symmetry/point");
            }
            if(t==last-U(pre)) {
                std::stringstream stream;
                f.dump(stream);
                std::string key,count;
                int ver,howMany;
                stream>>key>>ver>>howMany>>count;
                for(int k=0;k<howMany;++k) {
                    int dim,ax,ay,bx,by;
                    std::string x,y,len;
                    stream>>key>>dim>>x>>y>>ax>>ay>>bx>>by>>len;
                    require(key=="TILE","symmetry/dump");
                    Wide i=coordinate(len)/2,j=dim==2?coordinate(len)-i:0;
                    auto [a,d]=m.map(coordinate(x)+i*ax+j*bx,coordinate(y)+i*ay+j*by);
                    require(g.at(a,d),"symmetry/remote");
                }
            }
        }
        ++checked.mutants;
    }
    std::cout<<"OK "<<kinds<<" transformations of "<<c.certificate<<std::endl;
}

void sizeCases() {
    exercise(rectangle);
    exercise(spark);
    auto crop=readSoup(rectangle.pattern,25,35);
    auto normal=readSoup(dense.pattern);
    auto seed=readSoup(spark.pattern);
    auto a=compile(normal,64), b=compile(crop,64), c=compile(seed,64);
    require(scalar(normal)==scalar(seed),"one-cell transient");
    for(U t:{U(1),U(56),U(1234),rng(),last}) {
        require(a[t].population()==b[t].population() && b[t].population()==c[t].population(),
                "trimmed rectangle census");
        require(a[t].render(-31,-52,160,148)==b[t].render(-51,-67,160,148),"rectangle shifted");
        require(a[t].render(-31,-52,160,148)==c[t].render(-31,-52,160,148),"spark gone");
        checked.windows+=4;
        checked.populations+=2;
    }
    for(Size shape:{Size{1,3},Size{3,1},Size{2,2},Size{63,5},Size{65,7},Size{120,72},
                    Size{77,4},Size{129,19},Size{4096,1},Size{1,4096}}) {
        auto r=randomSoup(19231,shape);
        std::stringstream text;
        Initial{r,shape}.write(text);
        auto read=Initial::read(text);
        require(read.size==shape && read.cells==r,"size round trip");
        auto w=compile(r,32);
        for(U t=0;t<=32;++t) {
            whole(w[t],r,t);
            if(t<32) r=scalar(r);
        }
    }
    std::cout<<"OK variable input sizes and extinct transient"<<std::endl;
}

// A skew chart whose bounding box is a poor estimate of its origin.
// Only the tests build this family. Neither the detector nor the verifier
// receives the component positions, the period, or the reference file.
Board overlay(const Board& x,const Board& y) {
    auto pts=unpack(x),more=unpack(y);
    pts.insert(pts.end(),more.begin(),more.end());
    return pack(std::move(pts));
}
void tiltedCases(bool rotations) {
    constexpr int k=500;
    auto body=recurrence::shift(readPattern("examples/p90-rake-factory.txt"),{0,200+6*k});
    auto ships=[](bool bad) {
        auto xs=readPattern(bad?"examples/overtake-bad.txt":"examples/overtake.txt");
        std::vector<Pt> glider,light;
        for(auto [x,y]:unpack(xs)) {
            if(x>=53) glider.push_back({x+37+k,105+k-y});
            if(y>=55) light.push_back({x+37,105-y});
        }
        return std::pair{pack(glider),pack(light)};
    };
    auto [g,l]=ships(false);
    auto l2=ships(true).second;
    auto start=overlay(body,overlay(g,l));
    auto trap=overlay(body,overlay(g,l2));
    auto good=compile(start,1984);
    require(good.area() && good.status()=="certified_contact" &&
            good.checkpoint()==1624 && good.period()==180,"skew contact discovery");
    require(exportCert(good)==contents("certificates/tilted.scj"),"tilted certificate");
    require(good.area()->layers.size()==2,"tilted layer count");
    auto path=good.area()->layers[1].cut.path;
    require(path && path->axes==Pt{1,-1} && path->stride==1 && path->lead==0,"nonzero slope");
    require(decimal(good[Big::time("18446744073709551616")].population())==
            "472614398501303444432857357604899968","tilted beyond u64");
    reject(start,replaceOnce(exportCert(good),"SCJ10","SCP9"));
    reject(trap,contents("certificates/rejected/tilted-bad.scj"));
    auto other=compile(trap,1984);
    require(other.covers(last) && other.status()=="certified_encounter","missed skew encounter");
    require(exportCert(other)==contents("certificates/tilted-recovered.scx"),"skew encounter certificate");
    inspectHuge(other,false);
    require(other[2113].population()==11345 && other[last].population()+5==good[last].population(),
            "skew encounter count");
    if(rotations) {
        const Wide far=Wide(1)<<64;
        const auto ref=good[Big(far)];
        auto checkShip=[&](const World& w,const Symmetry& m,const Board& xs,Wide dx,Wide dy) {
            auto f=w[Big(far)];
            for(auto p:unpack(xs)) for(int i=-1;i<=1;++i) for(int j=-1;j<=1;++j) {
                Wide x=dx+p.x+i,y=dy+p.y+j;
                auto [a,b]=m.map(x,y);
                require(ref.at(x,y)==f.at(a,b),"tilted far motion under symmetry");
                if(!i && !j) require(f.at(a,b),"missing reflected spaceship");
            }
        };
        for(int i=0;i<8;++i) {
            Symmetry m{i};
            auto shifted=m.apply(start,false);
            auto w=compile(shifted,1984);
            require(w.certified() && w.area() && w[Big(far)].population()==ref.population(),
                    "tilted symmetry "+std::to_string(i));
            checkShip(w,m,g,far/4,-far/4);
            checkShip(w,m,l,far/2,0);
            auto expected=recurrence::evolve(shifted,2113);
            whole(w[2113],expected,2113);
            ++checked.mutants;
            std::cout<<"OK skew symmetry "<<i<<std::endl;
        }
    }
    Stepper s1,s2,s3;
    constexpr int end=113+4*k;
    const Pt witness{120+2*k,49};
    for(int t=0;t<=end;++t) {
        require(good[t].population()==population(start),"skew growth count");
        ++checked.populations;
        if(t<10 || t%157==0 || t==1624 || t==1984 || t>=end-1) {
            require(overlay(body,overlay(g,l))==start,"skew reference overlay");
            whole(good[t],start,t);
            whole(other[t],trap,t);
            auto estimate=overlay(body,overlay(g,l2));
            if(t<end) require(trap==estimate,"early error in tilted prediction");
            else require(at(trap,witness) && !at(estimate,witness),"missing delayed birth");
        }
        if(t==end) break;
        s1.step(start);s2.step(trap);s3.step(body);
        g=scalar(g);l=scalar(l);l2=scalar(l2);
    }
    inspect(good,end,&start);
    inspect(other,end,&trap);
    for(int t=end+1;t<=2350;++t) {
        s2.step(trap);
        if(t<=end+7 || t==2163 || t==2164 || t>=2348) whole(other[t],trap,t);
    }
    inspect(other,2350,&trap);
    inspect(good,last);
    std::cout<<"OK tilted chart, first extra birth (1120,49) at t=2113"<<std::endl;
}

// Compare complete frames to a deliberately incorrect superposition.
// In one case the census still agrees on the first incorrect frame.
void delayedCases() {
    auto trap=readPattern("examples/same-count.txt");
    auto ships=readPattern("examples/overtake.txt");
    auto bad=readPattern("examples/overtake-bad.txt");
    reject(trap,contents("certificates/rejected/same-count.scj"),64);
    reject(bad,contents("certificates/rejected/overtake-bad.scj"),64);
    require(!compile(trap,64).covers(last),"same-count acceptance");
    std::vector<Pt> high,low;
    for(auto p:unpack(trap)) (p.y<40?low:high).push_back(p);
    Board a=pack(low),b=pack(high);
    for(int t=0;t<=110;++t) {
        auto combined=overlay(a,b);
        if(t==110) {
            require(population(combined)==4173 && population(trap)==4173,"census cancellation");
            require(!at(combined,{31,87}) && at(combined,{32,87}),"predicted exchange");
            auto cells=unpack(combined);
            for(auto& p:cells) if(p==Pt{32,87}) p={31,87};
            require(pack(cells)==trap,"wrong pair of exchanged cells");
            break;
        }
        require(combined==trap,"early same-count mismatch");
        a=scalar(a);b=scalar(b);trap=scalar(trap);
    }
    a=readPattern("examples/rectangle.txt");
    low.clear();high.clear();
    for(auto p:unpack(bad)) {
        if(p.x>=53) high.push_back(p);
        if(p.y>=55) low.push_back(p);
    }
    b=pack(high);
    auto light=pack(low),actual=bad;
    for(int t=0;t<=113;++t) {
        auto combined=overlay(a,overlay(b,light));
        if(t==113) {
            require(!at(combined,{83,56}) && at(actual,{83,56}),"wrong overtake birth");
            break;
        }
        require(combined==actual,"early overtake mismatch");
        a=scalar(a);b=scalar(b);light=scalar(light);actual=scalar(actual);
    }
    const auto huge=Big::time("1"+std::string(100,'0'));
    auto model=compile(ships,64);
    auto shift=[](const Board& src,int k) {
        auto xs=unpack(src);
        for(auto& p:xs) {
            if(p.x>=53) p.x+=k;
            if(p.y>=55) p.y+=k;
        }
        return pack(std::move(xs));
    };
    for(int k:{0,1,100,4034}) {
        auto good=compile(shift(ships,k),64);
        require(good.covers(last) && good[huge].population()==model[huge].population(),
                "unbounded delayed encounter");
        require(good.area() && good.area()->layers.size()==2,"delayed encounter layers");
        for(auto& part:good.area()->layers)
            require(part.cut.path && part.cut.path->contact && !part.cut.path->lead,"delay as lead");
        if(k==4034) require(good[16249].population()==66137754,"largest delayed witness");
        auto initial=shift(bad,k);
        auto other=compile(initial,64);
        require(other.covers(last) && other.status()=="certified_encounter","missed future overtake");
        auto encoded=exportCert(other);
        std::istringstream stream(encoded);
        auto copy=replay(initial,stream,64);
        auto& meeting=copy.area()->meeting->spec;
        require(meeting.skip==13+k && meeting.span==3,"skip and collision length");
        const int start=112+4*k;
        for(int j=-7;j<=12;++j) {
            int t=start+j;
            int change=j<1?0:j==1?1:j==2?0:j==3?-2:j==4?-3:-5;
            auto target=good[t].population()+change;
            require(other[t].population()==target && copy[t].population()==target,
                    "collision population");
            require(other[Big(t)].population()==target && copy[Big(t)].population()==target,
                    "arbitrary integer collision population");
            ++checked.populations;
            rule(copy[t],copy[t+1],83+2*k,56+k);
        }
        require(other[start+1].at(83+2*k,56+k) && !good[start+1].at(83+2*k,56+k),
                "missing collision cell");
        require(other[huge].population()+5==good[huge].population() &&
                copy[huge].population()==other[huge].population(),"post-encounter huge time");
        inspectHuge(copy,false);
        if(k==4034) require(copy[16249].population()==66137755,"largest collision");
        if(k<=1) {
            for(int t=0;t<=160;++t) {
                if(t>=100 || t%8==0) {whole(other[t],initial,t);whole(copy[t],initial,t);}
                if(t>=105 && t<=125) {
                    inspect(copy,t,&initial);
                    window(copy[t],60,30,48,56,&initial);
                }
                initial=scalar(initial);
            }
        }
        if(!k) {
            require(encoded==contents("certificates/recovered.scx"),"collision certificate");
            for(auto head:{"-1 3 1 1 -1 -2 2 0","14 3 1 1 -1 -2 2 0","13 1 1 1 -1 -2 2 0",
                           "13 3 0 0 -1 -2 2 0","13 3 1 1 1 2 2 0","13 3 1 1 -1 -2 1 0",
                           "13 3 1 1 -1 -2 2147483647 0","13 2147483647 1 1 -1 -2 2 0",
                           "2147483647 3 1 1 -1 -2 2 0","13 3 1 1 -2147483648 -2 2 0"})
                reject(bad,replaceOnce(encoded,"13 3 1 1 -1 -2 2 0",head),64);
            reject(bad,replaceOnce(encoded,"67 39 69 41","67 39 68 41"),64);
            reject(bad,replaceOnce(encoded,"56 57 60 60","61 57 60 60"),64);
            reject(bad,replaceOnce(encoded,"1457 150","1457 151"),64);
            reject(bad,encoded+"extra",64);
            reject(ships,encoded,64);
            reject(bad,encoded,55);
            reject(bad,encoded,64,other.indexBytes()-1);
        }
    }
    std::cout<<"OK identical census at 110, delayed encounters through k=4034"<<std::endl;
}

// Verify a shared-neighborhood overlay and mutate its starting position.
// At dy=-1 the displaced glider and the core never overlap. The extra
// birth at t=6 is caused entirely by the combined neighbor counts.
void contactCases() {
    delayedCases();
    for(auto c:{touching,adjacent,touchingFour,passBy,overtake}) {
        exercise(c);
        auto b=readPattern(c.pattern);
        auto s=contents("certificates/"+c.certificate);
        reject(b,replaceOnce(s,"SCJ10","SCP9"));
    }
    auto root=readSoup("examples/contact-root.txt",83,93);
    auto bad=readSoup("examples/contact-bad.txt",83,93);
    auto cert=contents("certificates/contact-root.scj");
    auto altered=contents("certificates/rejected/contact-bad.scj");
    std::istringstream doc(cert);
    auto w=replay(root,doc,0);
    require(w.area() && w.status()=="certified_contact","contact replay");
    require(w[6].population()==1770 && w[5].population()==1746,"contact census");
    reject(root,replaceOnce(cert,"SCJ10","SCP9"));
    reject(root,replaceOnce(cert,"1 1 2 1 1 0","1 1 2 2 1 0"));
    reject(root,replaceOnce(cert,"61 66 63 68","61 66 62 68"));
    reject(root,altered);
    reject(bad,altered,0);
    reject(bad,replaceOnce(altered,"1 1 2 1 1 0","1 1 4 2 2 3"));
    auto automatic=compile(bad,64);
    require(!automatic.covers(last) && automatic[6].at(62,65) &&
            automatic[6].population()==1771 && automatic[5].population()==1746,"false contact");
    std::vector<Pt> ship,body;
    for(auto p:unpack(root)) {
        if(61<=p.x && p.x<=63 && 66<=p.y && p.y<=68) ship.push_back(p);
        else body.push_back(p);
    }
    auto shifted=[&](int dx,int dy) {
        auto pts=body;
        for(auto p:ship) pts.push_back(p+Pt{dx,dy});
        return pack(std::move(pts));
    };
    require(ship.size()==5 && shifted(0,-1)==bad,"contact mutation");
    auto g=pack(ship),x=pack(body),y=bad;
    for(int i=0;i<=6;++i) {
        auto z=unpack(x);
        for(auto p:unpack(g)) z.push_back(p+Pt{0,-1});
        auto predicted=pack(z);
        if(i<6) require(y==predicted,"early contact");
        else {
            require(!at(predicted,{62,65}),"not a new cell");
            z.push_back({62,65});
            require(pack(z)==y,"unexpected difference at generation six");
        }
        whole(automatic[i],y,i);
        g=scalar(g);x=scalar(x);y=scalar(y);
    }
    int passed=0,unknown=0;
    for(int dx=-4;dx<=5;++dx) for(int dy=-4;dy<=5;++dy) {
        auto b=shifted(dx,dy);
        auto other=compile(b,64);
        require(other.covers(last)==(dx+dy>=0),"placement theorem");
        if(dx+dy<0) {
            auto one=recurrence::shift(pack(ship),{dx,dy}),two=pack(body),both=b;
            int error=dx+dy<=-2?1:(dx%2?2:6);
            for(int t=0;t<=error;++t) {
                require((overlay(one,two)==both)==(t<error),"placement first mismatch");
                one=scalar(one);two=scalar(two);both=scalar(both);
            }
        }
        Stepper sim;
        if(other.covers(last)) ++passed;
        else ++unknown;
        int horizon=other.covers(last)?160:64;
        for(int i=0;i<=horizon;++i) {
            require(other[i].population()==population(b),"shifted count");
            ++checked.populations;
            if(i==0 || i==6 || i==64 || i==128 || i==horizon) whole(other[i],b,i);
            sim.step(b);
        }
        if(other.covers(last)) {
            require(other.area()!=nullptr,"unexpected certificate type");
            std::istringstream src(exportCert(other));
            auto check=replay(shifted(dx,dy),src,64);
            require(other[last].population()==check[last].population(),"shifted replay");
            inspect(other,last);
        }
        ++checked.mutants;
    }
    require(passed==64 && unknown==36,"placement classification");
    std::cout<<"OK 100 placements, certified="<<passed<<" unknown="<<unknown<<std::endl;
}

void negatives() {
    auto a=readSoup(dense.pattern),one=readSoup(extra1.pattern);
    std::string chart=contents("certificates/"+dense.certificate);
    auto layer=contents("certificates/"+extra1.certificate);
    reject(a,replaceOnce(chart,"1457 150 8","1458 150 8"));
    reject(a,replaceOnce(chart,"1537 154 8","1537 155 8"));
    reject(a,replaceOnce(chart,"1587 154 8","1587 154 0"));
    reject(a,replaceOnce(chart,"2 0 0 2","2 0 2 0"));
    reject(a,replaceOnce(chart,"2 0 0 2","2 0 0 -2"));
    reject(a,replaceOnce(chart,"2 0 0 2","-2147483648 0 0 2"));
    reject(a,replaceOnce(chart,"5 3\n","2147483647 3\n"));
    reject(a,replaceOnce(chart,"56 4 ","57 4 "));
    reject(a,chart,1000,8192);
    reject(one,chart);
    reject(one,replaceOnce(layer,"145 1 1","145 0 0"));
    reject(one,replaceOnce(layer,"145 1 1","148 1 1"));
    reject(one,replaceOnce(layer,"SCL4 1","SCL4 33"));
    reject(one,replaceOnce(layer,"1 1 145","0 0 145"));
    auto inside=readSoup(insideOne.pattern);
    auto path=contents("certificates/"+insideOne.certificate);
    for(auto line:{"56 54 58 56 1 1 2 1 2 0","56 54 58 56 1 1 1 1 1 0",
                   "56 54 58 56 1 1 0 0 0 0","56 54 58 56 1 1 2 1 1 -1",
                   "56 54 58 56 1 1 2 1 1 2147483647","56 54 58 56 1 1 2 -2147483648 1 0",
                   "56 54 58 56 -1 -1 2 -1 -1 0","56 54 55 56 1 1 2 1 1 0",
                   "55 31 77 78 1 1 2 1 1 0","56 54 58 56 1 1 258 129 129 0"})
        reject(inside,replaceOnce(path,"56 54 58 56 1 1 2 1 1 0",line));
    auto alternate=replaceOnce(path,"56 54 58 56 1 1 2 1 1 0","56 54 58 56 1 1 4 2 2 7");
    std::istringstream changed(alternate);
    auto alt=replay(inside,changed);
    require(decimal(alt[last].population())==insideOne.expected,"alternative ray stride");
    reject(inside,layer);
    reject(one,path);
    auto pairBoard=readPattern(diverging.pattern);
    auto pairCert=contents("certificates/"+diverging.certificate);
    for(auto change:{"1 -2 -480 -15 15","0 0 -480 15 -15","1 -2 -480 16 -15",
                     "1 -2 -480 15 -16","1 -2 10000 15 -15","1 -2 -480 1000000001 -15",
                     "1 -2 -480 15 -2147483648"})
        reject(pairBoard,replaceOnce(pairCert,"1 -2 -480 15 -15",change));
    reject(pairBoard,replaceOnce(pairCert,"SCM7 904 60 2","SCM7 904 60 13"));
    reject(pairBoard,replaceOnce(pairCert,"SCM7 904 60 2","SCM7 904 60 1"));
    reject(pairBoard,replaceOnce(pairCert,"SCR2 0","SCR2 1"));
    reject(pairBoard,replaceOnce(pairCert,"5646 285 15","5646 285 16"));
    auto four=readPattern(fourWays.pattern);
    auto tree=contents("certificates/"+fourWays.certificate);
    for(auto side:{"0","-1","2147483647","4","-2147483648"})
        reject(four,replaceOnce(tree,"2 1 0 408",std::string(side)+" 1 0 408"));
    reject(four,replaceOnce(tree,"1 0 1 220","2 0 1 220"));
    reject(four,replaceOnce(tree,"SCT8","SCM7"));
    reject(four,replaceOnce(tree,"2 1 0 408 0 0","2 1 0 408 1 0"));
    reject(four,replaceOnce(tree,"1 0 1 220 0 0","1 0 1 220 0 -1"));
    reject(four,replaceOnce(tree,"1 0 1 220","1 0 1 0"));
    auto band=contents("certificates/"+large.certificate);
    auto d=readSoup(large.pattern);
    // This weaker overlap misses the two-age case at the phase wrap.
    reject(d,replaceOnce(band,"10837 5378","10837 2690"));
    reject(d,replaceOnce(band,"18174 2690","18174 2"));
    reject(d,replaceOnce(band,"-22335 2","-22335 1"));
    reject(d,replaceOnce(band,"1 1 1 -1","1 1 1 1"));
    reject(d,replaceOnce(band,"2688 658","-2147483648 658"));
    reject(d,replaceOnce(band,"2688 8064 10837","2689 8064 10837"));
    auto other=contents("certificates/"+shortFactory.certificate);
    auto p=readPattern(factory.pattern);
    reject(p,replaceOnce(other,"0 180 ","0 181 "));
    reject(p,other.substr(0,other.size()-6));
    reject(p,other+"1");
    auto curve=contents("certificates/"+channel.certificate);
    auto fork=contents("certificates/"+diagonal.certificate);
    // Overlapping or inverted seams, non-integral tiling, and an opening
    // too close to an age boundary are invalid independent of the seed.
    reject(a,replaceOnce(curve,"1 0 136","1 1 136"));
    reject(a,replaceOnce(curve,"1 0 136","0 0 136"));
    reject(a,replaceOnce(curve,"1 0 136","1 0 -2147483648"));
    reject(a,replaceOnce(curve,"3175 35 2","3175 0 2"));
    reject(a,replaceOnce(fork,"8836 1 2","9646 1 2"));
    reject(a,replaceOnce(fork,"8836 1 2","1657 1 2"));
    reject(a,replaceOnce(fork,"8836 1 2","8836 1 -1"));
    reject(a,replaceOnce(fork,"8836 1 2","8836 1 0"));
    reject(a,replaceOnce(fork,"8836 1 2","8836 1 2147483647"));
    reject(a,replaceOnce(fork,"8836 1 2","8836 -2147483648 2"));
    reject(a,replaceOnce(fork,"-1 -1 -1 1","1 0 1 1"));
    reject(a,replaceOnce(fork,"SCB3","SCW5 1 0 0 SCB3"));
    // A real 64x64 counterexample to accepting a quadratic transient.
    auto b=readSoup("examples/late-block.txt");
    auto fake=compile(a,64);
    auto early=compile(b,64);
    require(!early.certified() && !early.covers(last) && early.covers(64),"not fail-closed");
    try {(void)early[last];require(false,"access to uncertified frame");} catch(const Unknown&) {}
    reject(b,"SCL4 1\n-1 -1 -2 0 0\n"+chart);
    // Temporary agreement followed by collision. Even a long lead with
    // the correct zero displacement and stride must not be accepted.
    for(int lead:{0,1,7,10,11,12,13,28}) {
        reject(b,"SCP9 1\n0 0 1 1 0 0 1 0 0 "+std::to_string(lead)+"\n"+chart);
    }
    Stepper s;
    for(int t=0;t<=104;++t) {
        if(t>=56 && t<104) {
            auto points=unpack(b);
            require(population(b)==fake[t].population()+4,"premature population discrepancy");
            for(Pt q:points) require(fake[t].at(q.x,q.y) ||
                 ((q.x==0 || q.x==1) && (q.y==0 || q.y==1)),"premature cell discrepancy");
        }
        if(t==104) {
            require(population(b)==3790 && fake[t].population()+4==3789 && at(b,{2,1}) &&
                    !fake[t].at(2,1),"missing collision");
        } else s.step(b);
    }
    std::cout<<"OK forged certificates and delayed collision"<<std::endl;
}
#include "tests/mixed.hpp"

void journalTest() {
    Board b=readSoup("examples/late-block.txt");
    auto w=compile(b,384,64*1024);
    require(w.indexBytes()<=64*1024 && w.covers(0),"compacted index budget");
    Stepper s;
    int stop=-1;
    for(int t=0;t<=384 && w.covers(t);++t) {
        if(t%7==0 || t==w.checkpoint()) whole(w[t],b,t);
        require(w[t].population()==population(b),"checkpoint at reduced budget");
        stop=t;
        s.step(b);
    }
    require(stop>=16,"too few checkpoints");
    if(!w.certified()) require(!w.covers(U(stop)+1),"leaking unavailable history");
    auto p=readPattern(shortFactory.pattern);
    auto thin=compile(p,shortFactory.limit,800*1024);
    require(thin.band() && thin.band()->history.spacing>1 && thin.indexBytes()<=800*1024,
            "valid certificate under smaller budget");
    require(decimal(thin[last].population())==shortFactory.expected,"thin forecast");
    // Each copy shares a thread-safe, initially unmaterialized page.
    U when=last-(last-thin.checkpoint()-1)%thin.period();
    auto page=thin[when];
    std::vector<std::jthread> jobs;
    std::array<std::string,4> dump;
    for(int i=0;i<4;++i) jobs.emplace_back([&,i,page]{
        std::ostringstream out;
        page.dump(out);
        dump[i]=out.str();
    });
    for(auto& job:jobs) job.join();
    for(int i=1;i<4;++i) require(!dump[0].empty() && dump[i]==dump[0],"concurrent access");
    inspect(thin,when);
    std::cout<<"OK reduced budgets and concurrent lazy access"<<std::endl;
}
} // namespace

int main(int argc,char** argv) try {
    std::string mode=argc>1?argv[1]:"";
    if(mode.empty() || mode=="--all") {
        negatives();
        journalTest();
        for(auto c:{dense,variant,extra1,extra4,moving,diverging,crossed,fourWays,factory,shortFactory,classic,feedback})
            exercise(c);
    }
    if(mode.empty() || mode=="--fuzz" || mode=="--all") {
        symmetry(dense,24);symmetry(variant,16);
        symmetry(extra4,16);symmetry(moving,8);symmetry(shortFactory,8);symmetry(diverging,8);
    }
    if(mode=="--tree" || mode=="--all") {
        if(mode=="--tree") {negatives();exercise(crossed);exercise(fourWays);}
        symmetry(crossed,8);symmetry(fourWays,8);
    }
    if(mode=="--sizes" || mode.empty() || mode=="--all") sizeCases();
    if(mode=="--mixed" || mode=="--mixed-d4" || mode=="--all") mixedCases(mode!="--mixed");
    if(mode=="--tilted" || mode=="--tilted-d4" || mode=="--all") tiltedCases(mode!="--tilted");
    if(mode=="--contact" || mode.empty() || mode=="--all") contactCases();
    if(mode=="--paths" || mode.empty() || mode=="--all") {
        if(mode=="--paths") negatives();
        exercise(closeOne);exercise(insideOne);exercise(insideFour);
        symmetry(closeOne,16);symmetry(insideOne,24);symmetry(insideFour,24);
    }
    if(mode=="--long" || mode=="--all") exercise(large);
    if(mode=="--extended" || mode=="--all") {exercise(channel);exercise(diagonal);}
    if(!mode.empty() && mode!="--all" && mode!="--fuzz" && mode!="--long" && mode!="--extended"
       && mode!="--mixed" && mode!="--mixed-d4"
       && mode!="--tree" && mode!="--paths" && mode!="--sizes" && mode!="--contact" && mode!="--tilted" && mode!="--tilted-d4")
        throw std::invalid_argument("usage: regions_test [--fuzz|--tree|--paths|--sizes|--mixed|--mixed-d4|--contact|--tilted|--tilted-d4|--long|--extended|--all]");
    std::cout<<"PASS populations="<<checked.populations<<" boards="<<checked.boards
             <<" v2_dumps="<<checked.dumps<<" scalar_steps="<<checked.scalar
             <<" viewports="<<checked.windows<<" remote_steps="<<checked.rule
             <<" tile_samples="<<checked.extreme<<" transforms="<<checked.mutants
             <<" rejected="<<checked.rejected<<std::endl;
    return 0;
} catch(const std::exception& e) {
    std::cerr<<"FAIL: "<<e.what()<<std::endl;
    return 1;
}
