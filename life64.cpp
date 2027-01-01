// life64.cpp - exact random access to a Conway Life world on Z^2.
// Build with the .hpp files in this directory. The new region engines
// are also available through replay(), Frame::dump and the lean command.
// g++ -std=c++20 -O3 -pthread life64.cpp -o life64
// Define LIFE64_NO_MAIN to include this file in ONE translation unit.
//   auto world = life64::compile(life64::randomSoup(9553));
//   if (world.covers(t)) {
//       auto f=world[t]; bool live=f.at(x,y); auto n=f.population();
//       auto rows=f.render(-32,-32,128,128); // vector<string> of '.' and 'O'
//       f.forEachIn(-32,-32,128,128,[](life64::Wide x,life64::Wide y){ /* ... */ });
//   }
// world[uint64_t] uses signed __int128 coordinates and population.
// world["18446744073709551616"], world[Big::time("18446744073709551616")]
// and world[__uint128_t(1)<<64] use Big time, coordinates and population.
// decimal(value) formats all supported integer types. Pass
// a seed or use readSoup(path, width, height) with '.'/'O' or '0'/'1'.
// The default size is 64x64. randomSoup(seed,width,height) accepts 1..4096
// on each axis. Example: superca solve 80x48 42 50000 0 18446744073709551615
// +x is right, +y down, top-left input cell=(0,0), outside initially dead.
// compile(board, generation_limit=50000, index_budget_bytes=512 MiB).
// This is a sufficient certificate search, not a complete decision procedure.
// An uncovered time throws Unknown. A Frame owns its data even if World dies.
// Try: life64 info 9553 50000 0 4096 18446744073709551615
//      life64 dump 9553 50000 18446744073709551615
//      life64 view 0 50000 123456789 0 0 64 32
//      life64 selftest
#include <compare>
#include <type_traits>
#include <string_view>
#include <memory>
#include <map>
#include <set>
#include <sstream>
#include <exception>
#include <mutex>
#include <cctype>
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <optional>
#include <random>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>
#include <tuple>
#include <numeric>

namespace life64 {
using Wide=__int128_t;
using U = std::uint64_t;
using I = std::int64_t;
#include "big.hpp"
struct Pt {
    int x,y;
    bool operator==(const Pt&) const = default;
    Pt operator+(Pt b) const { return {x+b.x,y+b.y}; }
    Pt operator-(Pt b) const { return {x-b.x,y-b.y}; }
};
constexpr I stride = I(1)<<32, bias = stride/2;
I key(Pt p) { return I(p.y)*stride + bias + (p.x>>6); }
U mask(Pt p) { return U(1)<<(p.x&63); }
struct Word {
    I k; U bits;
    bool operator==(const Word&) const = default;
};
using Board=std::vector<Word>;
Board pack(std::vector<Pt> v) {
    std::sort(v.begin(),v.end(),[](Pt a,Pt b){
        return a.y<b.y || (a.y==b.y && a.x<b.x);
    });
    Board out;
    for (Pt p:v) {
        if (out.empty() || out.back().k!=key(p)) out.push_back({key(p),0});
        out.back().bits|=mask(p);
    }
    return out;
}
std::vector<Pt> unpack(const Board& b) {
    std::vector<Pt> out;
    for (auto [k,u]:b) {
        const int x=int(((k&(stride-1))-bias)*64),y=int(k>>32);
        for (;u;u&=u-1) out.push_back({x+std::countr_zero(u),y});
    }
    return out;
}
bool at(const Board& b,Pt p) {
    auto it=std::lower_bound(b.begin(),b.end(),key(p),[](Word a,I k){return a.k<k;});
    return it!=b.end() && it->k==key(p) && (it->bits&mask(p));
}
I population(const Board& b) {
    I n=0;
    for (auto w:b) n+=std::popcount(w.bits);
    return n;
}

// Sorted sparse 64-bit rows. The horizontal pass counts 3 adjacent bits per
// position. The vertical pass merges 3 sorted streams to count the 3x3 totals.
struct Stepper {
    struct Row { I k; U lo,hi,alive; };
    std::vector<Row> h;
    Board out;
    static U majority(U a,U b,U c) { return (a&b)|((a^b)&c); }
    void step(Board& b) {
        h.clear(); out.clear();
        for (std::size_t i=0;i<b.size();++i) {
            auto [k,v]=b[i];
            U l=i && b[i-1].k==k-1 ? b[i-1].bits : 0;
            U r=i+1<b.size() && b[i+1].k==k+1 ? b[i+1].bits : 0;
            if (!l && (v&1)) {
                if (!h.empty() && h.back().k==k-1) h.back().lo|=U(1)<<63;
                else h.push_back({k-1,U(1)<<63,0,0});
            }
            U a=(v<<1)|(l>>63),c=(v>>1)|(r<<63);
            h.push_back({k,a^v^c,majority(a,v,c),v});
            if (!r && (v>>63)) h.push_back({k+1,1,0,0});
        }
        const I sentinel=std::numeric_limits<I>::max()/2;
        h.push_back({sentinel,0,0,0});
        const Row *u=h.data(),*v=u,*w=u;
        while (w->k!=sentinel) {
            I k=std::min({u->k-stride,v->k,w->k+stride});
            U a=0,b0=0,c=0,aa=0,bb=0,cc=0,alive=0;
            if (u->k-stride==k) {a=u->lo;aa=u->hi;++u;}
            if (v->k==k) {b0=v->lo;bb=v->hi;alive=v->alive;++v;}
            if (w->k+stride==k) {c=w->lo;cc=w->hi;++w;}
            U ones=a^b0^c, carry=majority(a,b0,c), s=aa^bb^cc;
            U twos=s^carry, fours=majority(aa,bb,cc)^(s&carry);
            // Including the center: total 3, or total 4 with a live center.
            // 8 and 9 wrap to 0 and 1, neither of which can pass.
            U next=(ones&twos&~fours) | (alive&~ones&~twos&fours);
            if (next) out.push_back({k,next});
        }
        b.swap(out);
    }
};

// Does there exist a NONNEGATIVE integer j with |delta+j*speed|<=r on BOTH axes?
// Clip a shared integer interval, without ever evaluating j*speed at large j.
bool intersects(Pt delta,Pt speed,int r) {
    I lo=0,hi=std::numeric_limits<I>::max();
    auto clip=[&](I d,I v) {
        if (v<0) {v=-v;d=-d;}
        if (!v) return -r<=d && d<=r;
        I low=std::max<I>(0,-r-d), high=r-d;
        if (high<low) return false;
        lo=std::max(lo,(low+v-1)/v);
        hi=std::min(hi,high/v);
        return lo<=hi;
    };
    return clip(delta.x,speed.x) && clip(delta.y,speed.y);
}

// A moving object can leave one new, stationary patch per cycle. At cycle k,
// earlier deposits have offsets j*v, 0 <= j < k. For an object moving by w,
// separation from those patches is certified by ruling out a collision for
// delta + w + a*w + b*(w-v), a=k-j-1 >= 0, b=j >= 0.
// The cases w=0 and w=v reduce to exact one-dimensional time tests.
// Other velocities get a conservative separating-axis test.
bool clearOfTrail(Pt delta,Pt w,Pt v) {
    if (w==Pt{}) return !intersects(delta,Pt{}-v,2);
    if (w==v) return !intersects(delta+w,v,2);
    auto axis=[](int d,int m,int n) {
        return (d>2 && m>=0 && n>=0) || (d< -2 && m<=0 && n<=0);
    };
    return axis(delta.x+w.x,w.x,w.x-v.x) || axis(delta.y+w.y,w.y,w.y-v.y);
}

// Independent periodic parts. If B is the checkpoint and L the period,
// state(k*L+r) = union_i (phase[i][r] + k*delta[i])
//               union_{0<=j<k} (deposit + j*drift).
// The newest partially formed deposit is included in the moving phase.
// A phase represents the whole finite part and may contain many objects.
struct Motion {
    Pt delta;
    std::vector<Board> phases;
};
struct Proof {
    int period=0;
    std::vector<Motion> groups;
    std::vector<Pt> deposit;
    Pt drift{};
    std::vector<std::vector<Pt>> stream{};
};

// A second inductive certificate: B evolves to B + E in L steps. E on
// its own translates by v in L steps. At phase r the added copies are
// E_r + j*v, 0 <= j < k. Verify separation for every j, not just the
// first two emissions. This also checks ships rushing back into the gun.
std::optional<Proof> emitter(const Board& b,const Board& end,int L) {
    for(auto w:b) {
        auto it=std::lower_bound(end.begin(),end.end(),w.k,
            [](Word a,I k){return a.k<k;});
        if(it==end.end() || it->k!=w.k || (it->bits&w.bits)!=w.bits) return {};
    }
    Proof p;
    p.period=L;
    for(Pt q:unpack(end)) if(!at(b,q)) p.deposit.push_back(q);
    if(p.deposit.empty()||p.deposit.size()>64) return {};
    Board a=b,e=pack(p.deposit);
    Stepper st;
    p.groups.push_back({{0,0},{}});
    for(int r=0;r<L;++r) {
        if(population(e)!=I(p.deposit.size())) return {};
        p.groups[0].phases.push_back(a);
        p.stream.push_back(unpack(e));
        st.step(a); st.step(e);
    }
    auto finish=unpack(e);
    if(finish.size()!=p.deposit.size()) return {};
    Pt v=finish[0]-p.deposit[0];
    if(v==Pt{} || std::abs(v.x)>L || std::abs(v.y)>L) return {};
    for(std::size_t i=0;i<finish.size();++i)
        if(finish[i]!=p.deposit[i]+v) return {};
    p.drift=v;
    for(int r=0;r<L;++r) {
        auto core=unpack(p.groups[0].phases[r]);
        for(Pt i:p.stream[r]) {
            for(Pt j:core) if(intersects(i-j,v,2)) return {};
            for(Pt j:p.stream[r]) if(intersects(i-j+v,v,2)) return {};
        }
    }
    return p;
}

// Propose a partition from two snapshots. This greedy guess is NOT the proof.
// An incorrect partition can only cause missed certificates.
std::optional<Proof> certify(const Board& b,int period) {
    if (period<=0 || period>288 || period%4) return {};
    Stepper step;
    Board end=b;
    for (int j=0;j<period;++j) step.step(end);
    const I growth=population(end)-population(b);
    if(growth>0 && growth<=64)
        if(auto e=emitter(b,end,period)) return e;
    const bool trail=growth>0 && period==288;
    if (!trail && growth!=0) return {};
    int d=period/4;
    std::array<Pt,10> shifts{{
        {0,0},{d,d},{d,-d},{-d,d},{-d,-d},{2*d,0},{-2*d,0},{0,2*d},{0,-2*d}
    }};
    std::array<std::vector<Pt>,10> initial;
    std::vector<Pt> unmatched,deposit;
    for (Pt p:unpack(b)) {
        std::size_t i=0;
        while (i<9 && !at(end,p+shifts[i])) ++i;
        if (i==9) {
            if (!trail) return {};
            unmatched.push_back(p);
            i=0;
        }
        initial[i].push_back(p);
    }
    if (trail) {
        // Guess a diagonal c/12 head. The cut is only a search heuristic.
        if (unmatched.empty()) return {};
        bool found=false;
        for (int sx:{-1,1}) for (int sy:{-1,1}) {
            Pt v={sx*(period/12),sy*(period/12)};
            auto projection=[&](Pt p){return sx*p.x+sy*p.y;};
            if (found || !std::all_of(unmatched.begin(),unmatched.end(),
                   [&](Pt p){return at(end,p+v);})) continue;
            int front=projection(unmatched.front()),rear=front;
            for (Pt p:unmatched) {
                front=std::max(front,projection(p)); rear=std::min(rear,projection(p));
            }
            for (int cut=std::min(front-80,rear);cut>=front-192;--cut) {
                if (std::any_of(initial[0].begin(),initial[0].end(),[&](Pt p){
                    return projection(p)<cut && projection(p)>=cut-4;
                })) continue;
                std::vector<Pt> head,rest;
                for (Pt p:initial[0]) (projection(p)>=cut?head:rest).push_back(p);
                if (!std::all_of(head.begin(),head.end(),[&](Pt p){return at(end,p+v);})) continue;
                initial[0]=std::move(rest); initial[9]=std::move(head);
                shifts[9]=v;
                found=true;
                break;
            }
        }
        if (!found) return {};
        Board result=pack(initial[9]);
        for (int i=0;i<period;++i) step.step(result);
        if (I(unpack(result).size())!=I(initial[9].size())+growth) return {};
        Board head=pack(initial[9]);
        for (Pt p:unpack(result)) if (!at(head,p-shifts[9])) deposit.push_back(p);
        // Limit the constant work of an inverse trail lookup. Bigger trails
        // simply fail this sufficient test; no cells are ever truncated.
        if (I(deposit.size())!=growth || deposit.size()>64) return {};
        Board stationary=pack(deposit);
        step.step(stationary);
        if (stationary!=pack(deposit)) return {};
        for (Pt p:deposit) {
            for (Pt q:deposit)
                if (intersects(p-q+shifts[9],shifts[9],2)) return {};
        }
    }
    std::array<Board,10> parts;
    std::vector<int> ids;
    for (int i=0;i<10;++i) if (!initial[i].empty()) {
        parts[i]=pack(initial[i]); ids.push_back(i);
    }
    Proof answer{period,{},deposit,shifts[9]};
    for (int i:ids) {
        answer.groups.push_back({shifts[i],{}});
        answer.groups.back().phases.reserve(period);
    }
    for (int phase=0;phase<period;++phase) {
        for (std::size_t a=0;a<ids.size();++a)
            answer.groups[a].phases.push_back(parts[ids[a]]);
        if (ids.size()>1 || (!ids.empty() && ids.front()!=0)) {
            std::array<std::vector<Pt>,10> live;
            for (int i:ids) live[i]=unpack(parts[i]);
            if (trail) {
                for (int i:ids) for (Pt p:live[i]) for (Pt q:deposit)
                    if (!clearOfTrail(p-q,shifts[i],shifts[9])) return {};
            }
            for (int i:ids) if (i!=0) {
                for (Pt p:live[i]) {
                    // Radius-1 neighborhoods in different parts must stay disjoint.
                    for (int j:ids) if (j<i) {
                        for (Pt q:live[j])
                            if (intersects(p-q,shifts[i]-shifts[j],2)) return {};
                    }
                }
            }
        }
        for (int i:ids) step.step(parts[i]);
    }
    // Equality of full sets after one period, not a population or hash match.
    // Translation invariance + the separation test prove the result by induction.
    for (int i:ids) {
        for (auto& p:initial[i]) p=p+shifts[i];
        if (i==9) initial[i].insert(initial[i].end(),deposit.begin(),deposit.end());
        if (parts[i]!=pack(initial[i])) return {};
    }
    return answer;
}


U number(const std::string& s) {
    U n=0;
    auto [end,err]=std::from_chars(s.data(),s.data()+s.size(),n);
    if (err!=std::errc() || end!=s.data()+s.size()) throw std::runtime_error("invalid uint64: "+s);
    return n;
}
int bounded(const char* s,int max,int min=0) {
    U n=number(s);
    if (n>U(max)||n<U(min)) throw std::runtime_error("out of range: "+std::string(s));
    return int(n);
}

#include "initial.hpp"

std::string decimal(Wide value) {
    __uint128_t n=value<0 ? __uint128_t(-(value+1))+1 : __uint128_t(value);
    std::string s;
    do { s+=char('0'+n%10); n/=10; } while(n);
    if (value<0) s+='-';
    std::reverse(s.begin(),s.end());
    return s;
}
template<class T> requires std::is_same_v<T,__uint128_t>
std::string decimal(T value) {return decimal(Big(value));}

Wide coordinate(std::string s) {
    bool neg=!s.empty() && s[0]=='-';
    std::size_t i=neg || (!s.empty() && s[0]=='+');
    if (i==s.size()) throw std::invalid_argument("missing digits");
    using Magnitude=__uint128_t;
    const Magnitude high=Magnitude(1)<<127;
    const Magnitude limit=neg?high:high-1;
    Magnitude n=0;
    for (;i<s.size();++i) {
        if(s[i]<'0' || s[i]>'9' || n>(limit-(s[i]-'0'))/10)
            throw std::invalid_argument("expected a signed 128-bit coordinate");
        n=10*n+(s[i]-'0');
    }
    if(neg && n==high) return std::numeric_limits<Wide>::min();
    return neg?-Wide(n):Wide(n);
}

// A finite snapshot. The sorted sparse array also provides a scan for export.
// A static table is built ONCE. It is accepted only if each key is reachable
// in <=16 probes. Compare full keys; a collision can never invent a cell.
struct Plane {
    Board words;
    std::vector<std::uint32_t> slots;
    U salt=0;
    I count=0;
    Pt low{},high{};
    static constexpr unsigned probes=16;
    std::size_t bucket(I k) const {
        U z=U(k)*0x9e3779b97f4a7c15ULL+salt;
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        return (z^(z>>32))&(slots.size()-1);
    }
    explicit Plane(Board b):words(std::move(b)),count(population(words)) {
        if (words.empty()) return;
        low={INT32_MAX,int(words.front().k>>32)};
        high={INT32_MIN,int(words.back().k>>32)};
        for(auto w:words) {
            int x=int(((w.k&(stride-1))-bias)*64);
            low.x=std::min(low.x,x+std::countr_zero(w.bits));
            high.x=std::max(high.x,x+63-std::countl_zero(w.bits));
        }
        if(words.size()<=8) return;
        if(words.size()>UINT32_MAX) throw std::length_error("too many rows");
        auto capacity=std::bit_ceil(words.size()*2);
        for(int attempt=0;attempt<48;++attempt) {
            if (attempt && attempt%12==0) capacity*=2;
            slots.assign(capacity,0);
            salt+=0x94d049bb133111ebULL;
            bool fits=true;
            for(std::size_t i=0;i<words.size();++i) {
                auto h=bucket(words[i].k);
                unsigned p=0;
                for(;p<probes && slots[h];++p) h=(h+1)&(capacity-1);
                if(p==probes) { fits=false; break; }
                slots[h]=std::uint32_t(i+1);
            }
            if(fits) return;
        }
        throw std::runtime_error("snapshot index construction failed");
    }
    bool test(const Big& x,const Big& y) const {
        if(!count || y<low.y || y>high.y || x<low.x || x>high.x) return false;
        return test(int(x),int(y));
    }
    bool test(Wide x,Wide y) const {
        if(!count || y<low.y || y>high.y || x<low.x || x>high.x) return false;
        Pt p{int(x),int(y)};
        I k=key(p);
        if(slots.empty()) {
            for(auto w:words) if(w.k==k) return (w.bits&mask(p))!=0;
        } else {
            auto h=bucket(k);
            for(unsigned i=0;i<probes;++i,h=(h+1)&(slots.size()-1)) {
                if(!slots[h]) return false;
                auto w=words[slots[h]-1];
                if(w.k==k) return (w.bits&mask(p))!=0;
            }
        }
        return false;
    }
    std::size_t bytes() const {
        return sizeof(Plane)+words.capacity()*sizeof(Word)+slots.capacity()*sizeof(std::uint32_t);
    }
};

struct Group {
    Pt delta;
    std::vector<Plane> phase;
};
struct Train {
    Pt delta;
    std::vector<std::vector<Pt>> phases;
};
namespace recurrence { struct Program; }
namespace regions { struct Program; }
namespace bands { struct Program; }
namespace mixed { struct Program; }
struct Data {
    std::vector<Plane> prefix;
    std::vector<Group> groups;
    std::vector<Pt> deposit;
    std::vector<std::vector<Pt>> stream;
    std::vector<Train> trains;
    std::shared_ptr<const recurrence::Program> program;
    std::shared_ptr<const regions::Program> area;
    std::shared_ptr<const bands::Program> band;
    std::shared_ptr<const mixed::Program> mixed;
    bool loop=false;
    Pt drift{};
    int stop=0,period=0;
    std::size_t bytes=0;
    std::string reason;
};
#include "recurrence.hpp"
#include "emissions.hpp"
#include "regions.hpp"
#include "bands.hpp"
#include "band_search.hpp"
#include "band_index.hpp"
#include "band_compiler.hpp"
#include "linear.hpp"
#include "mixed.hpp"
struct Unknown : std::out_of_range {
    Unknown():std::out_of_range("UNKNOWN: generation outside stored prefix, no certificate") {}
};
// With t<=2^64-1, locality bounds every live coordinate by 2^64+4095.
// Clamp before subtracting any translation, even for extreme signed inputs.
constexpr Wide bound=Wide(1)<<66;

class World;
template<class Z,class Tick> class BasicFrame {
    struct Piece { const Plane* plane; Z x,y; };
    std::shared_ptr<const Data> data;
    // The finite-speed bound is only needed for clipping. Keep the
    // constant bound for machine frames, use the true cone for Big.
    [[no_unique_address]] std::conditional_t<std::is_same_v<Z,Big>,Big,std::false_type> horizon;
    Z limit() const {
        if constexpr(std::is_same_v<Z,Big>) return horizon;
        else return bound;
    }
    std::array<Piece,10> pieces{};
    std::vector<BasicFrame> children;
    unsigned size=0;
    bool areaFrame=false,bandFrame=false;
    int pageTime=0;
    std::shared_ptr<bands::Lazy> page;
    // Exact saved pages need neither a copy nor a fresh hash table.
    const Board& pageWords() const {
        const auto& h=data->band->history;
        if(page) return page->get(h,pageTime).words;
        return h.pages[pageTime/h.spacing];
    }
    bool pageTest(Z x,Z y) const {
        if(page) return page->get(data->band->history,pageTime).test(x,y);
        if(x< -bands::maxAddress || x>bands::maxAddress ||
           y< -bands::maxAddress || y>bands::maxAddress) return false;
        return life64::at(pageWords(),{int(x),int(y)});
    }
    Tick cycles=0;
    unsigned phaseIndex=0;
    const std::vector<Pt>& repeat() const {
        return data->stream.empty() ? data->deposit : data->stream[phaseIndex];
    }
    template<class F> void forTrains(F&& fn) const {
        if(!cycles) return;
        if(data->trains.empty()) {
            if(!repeat().empty()) fn(repeat(),data->drift);
        } else for(const auto& tr:data->trains) fn(tr.phases[phaseIndex],tr.delta);
    }
    Z baseCount=0;
    friend class World;
    // The sawtooth certificate composes these same finite planes and one stream.
    friend class Saw195;
    explicit BasicFrame(std::shared_ptr<const Data> d):data(std::move(d)) {}
    void add(const Plane& p,Z x,Z y) {
        if(p.count) {
            pieces[size++]={&p,x,y};
            baseCount+=p.count;
        }
    }
    BasicFrame(std::shared_ptr<const Data> d,Tick t):BasicFrame(std::move(d)) {
        if constexpr(std::is_same_v<Z,Big>) {
            if(t<0) throw std::invalid_argument("negative generation");
            horizon=t+4095;
        }
        if(data->mixed) {
            children.reserve(2);
            for(const auto& child:{data->mixed->high,data->mixed->low}) {
                children.push_back(BasicFrame(child,t));
                baseCount+=children.back().population();
            }
        } else if (t<data->prefix.size()) {
            add(data->prefix[std::size_t(t)],0,0);
        } else if(data->band) {
            const auto& a=*data->band;
            if(t<Tick(a.base) || !a.p) {
                if(t>=a.history.counts.size()) throw Unknown();
                pageTime=int(t);
                baseCount=a.history.counts[pageTime];
            } else {
                Tick dt=t-Tick(a.base);
                bandFrame=true;
                phaseIndex=unsigned(dt%a.p);
                cycles=dt/a.p;
                pageTime=a.base+int(phaseIndex);
                baseCount=a.weights[phaseIndex].eval(cycles);
            }
            if(pageTime%a.history.spacing) page=std::make_shared<bands::Lazy>();
        } else if(data->area) {
            areaFrame=true;
            const auto& prog=*data->area;
            const Tick dt=t-Tick(data->stop);
            cycles=dt/prog.p;
            phaseIndex=unsigned(dt%prog.p);
            baseCount=prog.count(phaseIndex,Z(cycles));
        } else if(data->program) {
            const auto& prog=*data->program;
            auto q=prog.locate<Z,Tick>(t-Tick(data->stop));
            auto put=[&](int id,int phase,Z shift) {
                if(phase>=0) add(data->groups[id].phase[phase],shift*prog.axis.x,shift*prog.axis.y);
            };
            put(0,q.core,0); put(1,q.ship,q.shipAt);
            put(2,q.tip,q.tipAt); put(3,q.tail,0);
            cycles=q.copies;
            phaseIndex=unsigned((t-Tick(data->stop))%prog.p);
        } else {
            if(!data->period || t<Tick(data->stop)) throw Unknown();
            Tick dt=t-Tick(data->stop);
            cycles=dt/data->period;
            unsigned r=unsigned(dt%data->period);
            phaseIndex=r;
            if(data->loop) add(data->prefix[std::size_t(data->stop)+r],0,0);
            for(auto& g:data->groups)
                add(g.phase[r],Z(cycles)*g.delta.x,Z(cycles)*g.delta.y);
        }
    }
    // Intersect an interval of repeat indices with lo <= p+j*v <= hi.
    // Only nonnegative integers are divided, also when v is negative.
    static void clip(Z lo,Z hi,Z p,int v,Z& first,Z& last) {
        if(v<0) { std::swap(lo,hi); lo=-lo; hi=-hi; p=-p; v=-v; }
        if(p>hi || (!v && p<lo)) { last=-1; return; }
        if(!v) return;
        if(p<lo) first=std::max(first,(lo-p+v-1)/v);
        last=std::min(last,(hi-p)/v);
    }
    // Clip the two-dimensional integer domain before visiting any tile.
    // The inverse determinant gives an interval for i even at huge n.
    // Then the interval for j is a one-dimensional segment clip.
    template<class Emit> static void clipTerm(const regions::TermOf<Z>& a,Z x0,Z y0,
                                               Z x1,Z y1,Emit& emit) {
        using namespace regions;
        VecOf<Z> p=a.origin;
        if(!a.last || !a.dim) {
            if(x0<=p.x && p.x<=x1 && y0<=p.y && p.y<=y1) emit(p.x,p.y);
            return;
        }
        Z lo=0,hi=a.last;
        if(a.dim==1) {
            clip(x0,x1,p.x,a.a.x,lo,hi);
            clip(y0,y1,p.y,a.a.y,lo,hi);
            for(Z i=lo;i<=hi;++i) emit(p.x+i*a.a.x,p.y+i*a.a.y);
            return;
        }
        I d=det(a.a,a.b);
        I gx=a.b.y,gy=-a.b.x;
        if(d<0) {d=-d; gx=-gx; gy=-gy;}
        const Z k=gx*(x0-p.x)+gy*(y0-p.y);
        const Z dx=gx*(x1-x0),dy=gy*(y1-y0);
        const Z low=k+std::min<Z>(0,dx)+std::min<Z>(0,dy);
        const Z high=k+std::max<Z>(0,dx)+std::max<Z>(0,dy);
        lo=std::max(lo,-floorDiv(-low,d));
        hi=std::min(hi,floorDiv(high,d));
        for(Z i=lo;i<=hi;++i) {
            VecOf<Z> q=p+scaled(a.a,i);
            Z first=0,last=a.last-i;
            clip(x0,x1,q.x,a.b.x,first,last);
            clip(y0,y1,q.y,a.b.y,first,last);
            for(Z j=first;j<=last;++j) emit(q.x+j*a.b.x,q.y+j*a.b.y);
        }
    }
    template<class Emit> void visit(Z x0,Z y0,Z x1,Z y1,Emit& emit) const {
        for(unsigned i=0;i<size;++i) {
            const auto [s,dx,dy]=pieces[i];
            if(dx+s->high.x<x0 || dx+s->low.x>x1 ||
               dy+s->high.y<y0 || dy+s->low.y>y1) continue;
            for(auto w:s->words) {
                Z y=dy+(w.k>>32);
                if(y<y0) continue;
                if(y>y1) break;
                Z x=dx+((w.k&(stride-1))-bias)*64;
                if(x+63<x0 || x>x1) continue;
                for(U bits=w.bits;bits;bits&=bits-1) {
                    Z a=x+std::countr_zero(bits);
                    if(a>=x0 && a<=x1) emit(a,y);
                }
            }
        }
        // Never walk from the start of a trail to a far viewport.
        forTrains([&](const auto& points,Pt step){
            for(Pt p:points) {
                Z first=0,last=Z(cycles)-1;
                clip(x0,x1,p.x,step.x,first,last);
                clip(y0,y1,p.y,step.y,first,last);
                for(Z j=first;j<=last;++j)
                    emit(p.x+j*step.x,p.y+j*step.y);
            }
        });
    }
    // A child is either a chart or a clock. Prefix cells remain unit tiles.
    template<class Emit> void tiles(Emit& emit) const {
        if(areaFrame) {
            data->area->eachTerm(phaseIndex,Z(cycles),emit);
            return;
        }
        for(unsigned i=0;i<size;++i) {
            const auto& a=pieces[i];
            bands::scan(a.plane->words,[&](Pt p){
                emit(regions::TermOf<Z>{{a.x+p.x,a.y+p.y},{},{},0,0});
            });
        }
        forTrains([&](const auto& ps,Pt step){
            for(Pt p:ps) emit(regions::TermOf<Z>{regions::wide<Z>(p),step,{},Z(cycles)-1,1});
        });
    }
public:
    Z population() const {
        if(areaFrame || data->band) return baseCount;
        Z count=baseCount;
        forTrains([&](const auto& ps,Pt){count+=Z(cycles)*ps.size();});
        return count;
    }
    bool at(Z x,Z y) const {
        const Z bound=limit();
        if (x < -bound || x>bound || y < -bound || y>bound) return false;
        if(data->mixed) return children[0].at(x,y) || children[1].at(x,y);
        if(areaFrame) return data->area->contains(phaseIndex,x,y,Z(cycles));
        if(data->band) {
            if(!bandFrame) return pageTest(x,y);
            auto k=data->band->m.key(x,y,Z(cycles));
            return k && pageTest(k->x,k->y);
        }
        for(unsigned i=0;i<size;++i) {
            auto [s,dx,dy]=pieces[i];
            if(s->test(x-dx,y-dy)) return true;
        }
        bool found=false;
        forTrains([&](const auto& points,Pt step){
            for(Pt p:points) {
                Z d=step.x?x-p.x:y-p.y;
                int v=step.x?step.x:step.y;
                if(d%v) continue;
                Z j=d/v;
                if(j>=0 && j<cycles && x==p.x+j*step.x && y==p.y+j*step.y) {
                    found=true; break;
                }
            }
        });
        return found;
    }
    unsigned groups() const {
        if(data->mixed) return children[0].groups()+children[1].groups();
        if(data->band) return baseCount?1:0;
        if(!areaFrame) return size;
        return data->area->groups(phaseIndex,Z(cycles));
    }
    Tick repetitions() const {return cycles;}
    // Unbounded output cost! Check population() before enumerating a huge frame.
    template<class Emit> void forEach(Emit&& emit) const {
        if(data->mixed) {
            for(const auto& child:children) child.forEach(emit);
            return;
        }
        if(data->band) {
            auto& b=pageWords();
            if(bandFrame)
                data->band->eachTerm(b,Z(cycles),[&](const regions::TermOf<Z>& a){a.each(emit);});
            else bands::scan(b,[&](Pt p){emit(Z(p.x),Z(p.y));});
            return;
        }
        if(areaFrame) {
            const auto& prog=*data->area;
            prog.eachExtra(phaseIndex,Z(cycles),emit);
            prog.eachTerm(phaseIndex,Z(cycles),[&](const regions::TermOf<Z>& a){a.each(emit);});
            return;
        }
        const Z bound=limit();
        visit(-bound,-bound,bound,bound,emit);
    }
    template<class Emit> void forEachIn(Z x,Z y,int w,int h,Emit&& emit) const {
        if(w<0 || h<0) throw std::invalid_argument("negative window size");
        const Z bound=limit();
        if(!w || !h || x>bound || y>bound || x < -bound-w || y < -bound-h) return;
        if(data->mixed) {
            for(const auto& child:children) child.forEachIn(x,y,w,h,emit);
            return;
        }
        Wide area=Wide(w)*h;
        if((areaFrame && area>=Wide(groups())*3) ||
           (data->band && area>=Wide(data->band->history.counts[pageTime])*3)) {
            auto point=[&](Z a,Z b) {
                if(x<=a && a<x+w && y<=b && b<y+h) emit(a,b);
            };
            auto term=[&](const regions::TermOf<Z>& a){clipTerm(a,x,y,x+w-1,y+h-1,emit);};
            if(areaFrame) {
                auto& prog=*data->area;
                prog.eachExtra(phaseIndex,Z(cycles),point);
                prog.eachTerm(phaseIndex,Z(cycles),term);
            } else if(bandFrame) data->band->eachTerm(pageWords(),Z(cycles),term);
            else bands::scan(pageWords(),[&](Pt a){point(a.x,a.y);});
        } else if(areaFrame || data->band || area<baseCount) {
            for(int j=0;j<h;++j) for(int i=0;i<w;++i)
                if(at(x+i,y+j)) emit(x+i,y+j);
        } else visit(x,y,x+w-1,y+h-1,emit);
    }
    std::vector<std::string> render(Z x,Z y,int w,int h) const {
        if(w<0||h<0) throw std::invalid_argument("negative window size");
        std::vector<std::string> rows(h,std::string(w,'.'));
        forEachIn(x,y,w,h,[&](Z a,Z b){
            rows[std::size_t(b-y)][std::size_t(a-x)]='O';
        });
        return rows;
    }
    // V2 uses TILE dim x y ax ay bx by last. For dim=2, i,j>=0, i+j<=last.
    // For dim=1 j=0, for dim=0 i=j=0. V1 uses BLOCK records:
    // BLOCK offset_x offset_y repeat_count step_x step_y number_of_points
    // followed by relative (x,y) lines. Expand with j=0..repeat_count-1.
    void dump(std::ostream& out) const {
        if(data->mixed) {
            std::size_t n=0;
            auto count=[&](const auto&){++n;};
            for(const auto& child:children) child.tiles(count);
            out<<"LIFE64 2 "<<n<<" "<<decimal(population())<<"\n";
            auto write=[&](const regions::TermOf<Z>& a) {
                out<<"TILE "<<a.dim<<" "<<decimal(a.origin.x)<<" "<<decimal(a.origin.y)<<" "
                   <<a.a.x<<" "<<a.a.y<<" "<<a.b.x<<" "<<a.b.y<<" "<<decimal(a.last)<<"\n";
            };
            for(const auto& child:children) child.tiles(write);
            return;
        }
        if(data->band) {
            const auto& b=pageWords();
            if(bandFrame) data->band->dump(out,b,Z(cycles),baseCount);
            else {
                out<<"LIFE64 1 1 "<<decimal(baseCount)<<"\nBLOCK 0 0 1 0 0 "<<decimal(baseCount)<<"\n";
                bands::scan(b,[&](Pt p){out<<p.x<<" "<<p.y<<"\n";});
            }
            return;
        }
        if(areaFrame) {
            data->area->dump(out,Z(cycles),phaseIndex);
            return;
        }
        unsigned blocks=size;
        forTrains([&](const auto&,Pt){++blocks;});
        out<<"LIFE64 1 "<<blocks<<" "<<decimal(population())<<"\n";
        for(unsigned i=0;i<size;++i) {
            auto [s,x,y]=pieces[i];
            out<<"BLOCK "<<decimal(x)<<" "<<decimal(y)<<" 1 0 0 "<<s->count<<"\n";
            for(Pt p:unpack(s->words)) out<<p.x<<" "<<p.y<<"\n";
        }
        forTrains([&](const auto& points,Pt step){
            out<<"BLOCK 0 0 "<<cycles<<" "<<step.x<<" "<<step.y
               <<" "<<points.size()<<"\n";
            for(Pt p:points) out<<p.x<<" "<<p.y<<"\n";
        });
    }
};

using Frame=BasicFrame<Wide,U>;
using BigFrame=BasicFrame<Big,Big>;

template<class T> concept Native128 = std::is_same_v<T,Wide> || std::is_same_v<T,__uint128_t>;
template<class T> concept SignedTick = std::is_integral_v<T> && std::is_signed_v<T> && sizeof(T)<=8;

class World {
    std::shared_ptr<const Data> p;
    explicit World(std::shared_ptr<const Data> s):p(std::move(s)) {}
    friend World compile(Board,int,std::size_t);
    friend World compileSingle(Board,int,std::size_t);
    friend World replay(Board,std::istream&,int,std::size_t);
public:
    bool certified() const {return period()!=0 || p->program || p->mixed;}
    const mixed::Program* composite() const {return p->mixed.get();}
    const bands::Program* band() const {return p->band && p->band->p?p->band.get():nullptr;}
    const regions::Program* area() const {return p->area.get();}
    const recurrence::Program* program() const {return p->program.get();}
    std::string description() const {
        if(composite()) return composite()->describe();
        if(band()) return band()->describe();
        if(p->area) return p->area->describe(p->stop);
        return p->program?p->program->describe(p->stop):p->reason;
    }
    bool covers(U t) const {
        return certified() || t<p->prefix.size() || (p->band && t<p->band->history.counts.size());
    }
    int checkpoint() const {return p->stop;}
    int period() const {return p->band?p->band->p:p->area?p->area->p:p->period;}
    std::size_t growth() const {
        std::size_t n=p->deposit.size();
        for(const auto& tr:p->trains) n+=tr.phases[0].size();
        return n;
    }
    std::size_t streamCount() const {return p->trains.empty()?std::size_t(!p->stream.empty()):p->trains.size();}
    std::size_t indexBytes() const {return p->bytes;}
    std::string status() const {return p->reason;}
    bool fleet() const {
        return p->period>0 && !p->program && !p->area && !p->band &&
               p->deposit.empty() && p->stream.empty() && p->trains.empty();
    }
    bool linearGrowth() const {return linear::applicable(*p);}
    void writeLinear(std::ostream& out) const {
        if(!linearGrowth()) throw Unknown();
        linear::write(out,*p);
    }
    void writeFleet(std::ostream& out) const {
        if(!fleet()) throw Unknown();
        out<<"SCV12 "<<checkpoint()<<" "<<period()<<"\n";
    }
    Frame operator[](U t) const { return Frame(p,t); }
    bool covers(const Big& t) const {
        return t>=0 && (certified() || t<p->prefix.size() ||
                        (p->band && t<p->band->history.counts.size()));
    }
    BigFrame operator[](const Big& t) const {return BigFrame(p,t);}

    // A built-in conversion to uint64_t otherwise has higher priority
    // than Big's converting constructor, silently wrapping native 128-bit times.
    template<Native128 T> bool covers(T t) const {return covers(Big(t));}
    template<Native128 T> BigFrame operator[](T t) const {return (*this)[Big(t)];}
    bool covers(std::string_view t) const {return covers(Big::time(t));}
    BigFrame operator[](std::string_view t) const {return (*this)[Big::time(t)];}
    template<SignedTick T> bool covers(T t) const {return t>=0 && covers(U(t));}
    template<SignedTick T> Frame operator[](T t) const {
        if(t<0) throw std::invalid_argument("negative generation");
        return (*this)[U(t)];
    }
    template<class T> requires std::is_floating_point_v<T> bool covers(T) const = delete;
    template<class T> requires std::is_floating_point_v<T> Frame operator[](T) const = delete;
    // A standalone proof driver. Only regenerated cells, signed integers
    // and fixed tags enter the two literals. File names and input text
    // are never copied into executable Lean syntax.
    void writeLean(std::ostream& out,std::optional<Size> extent={},
                   std::optional<Big> target={}) const {
        if(target && *target<0) throw std::invalid_argument("expected a nonnegative time");
        if(!area() && !band() && !fleet() && !linearGrowth() && !program() && !composite()) throw Unknown();
        const bool meeting=area() && area()->meeting;
        const bool geometric=program()!=nullptr;
        const bool direct=meeting || fleet() || linearGrowth() || geometric || composite();
        const auto module=composite()?"MixKind":geometric?"GeoMemory":linearGrowth()?"LinearGrowth":
                          fleet()?"FleetGrowth":meeting?"MeetingFile":"Verified";
        const auto ns=composite()?"SuperCA.Mix":geometric?"SuperCA.Geometric":linearGrowth()?"SuperCA.Linear":
                      fleet()?"SuperCA.Fleet":meeting?"SuperCA.Meeting":"SuperCA";
        std::vector<Pt> live;
        int nx=64,ny=64;
        (*this)[0].forEach([&](Wide x,Wide y) {
            live.push_back({int(x),int(y)});
            nx=std::max(nx,int(x)+1);
            ny=std::max(ny,int(y)+1);
        });
        if(extent) {
            extent->validate();
            nx=extent->width; ny=extent->height;
            for(Pt q:live) if(q.x<0 || q.y<0 || q.x>=nx || q.y>=ny)
                throw std::invalid_argument("live cell outside requested initial rectangle");
        }
        std::vector<std::string> grid(ny,std::string(nx,'.'));
        for(Pt q:live) grid[q.y][q.x]='O';
        out<<"import "<<module<<"\nimport Dimensions\nset_option autoImplicit false\n"
           <<"open Region Space "<<ns<<"\nnamespace Generated\n"
              "def source := r#\"\n";
        for(const auto& row:grid) out<<row<<"\n";
        out<<"\"#\ndef cert := r#\"";
        if(composite()) composite()->write(out);
        else if(area()) area()->write(out,p->stop);
        else if(fleet()) writeFleet(out);
        else if(linearGrowth()) writeLinear(out);
        else if(geometric) program()->write(out,p->stop);
        else band()->write(out);
        const std::string expr=target?decimal(*target):"(2^64-1)";
        const std::string label=target?"atTarget":"atMax";
        const auto expected=target?decimal((*this)[*target].population()):
                                   decimal((*this)[UINT64_MAX].population());
        const bool mixedChart=composite() && (composite()->high->area || composite()->low->area);
        const bool hybrid=mixedChart && (composite()->high->program || composite()->low->program);
        out<<"\"#\ndef initial := cells source\n"
              "def model := (parse "<<(geometric || composite()?"initial ":"")<<"cert).getD default\n"
              "def extent : Extent := ⟨"<<nx<<","<<ny<<"⟩\n"
              "theorem dimensions : extent.matches source = true := by native_decide\n"
              "theorem outside (t : Nat) (x y : Int) (off : ¬ extent.inside t x y) :\n"
              "    run (live initial) t x y = false := extent.dead dimensions t x y off\n"
              "theorem acceptsFile : verifyFile source cert = true := by\n"
           <<(direct?"":"  apply fast_file\n")<<"  native_decide\n"
              "theorem valid : Sound initial model := file_sound acceptsFile\n"
              "theorem everyCell (t : Nat) : run (live initial) t = board initial t model := valid.full t\n"
              "theorem everyPopulation (t : Nat) :\n"
              "    Population (run (live initial) t) (population initial t model) := valid.size t\n"
              "private theorem instantiate {xs : List P} {w : "<<(direct?"Model":"Program")<<"} (s : Sound xs w)\n"
              "    (t n : Nat) (h : population xs t w = n) : Population (run (live xs) t) n := by\n"
              "  rw [← h]\n  exact s.size t\n"
              "theorem number : population initial "<<expr<<" model = "<<expected<<" := by native_decide\n"
              "theorem "<<label<<" : Population (run (live initial) "<<expr<<") "<<expected<<" :=\n"
              "  instantiate valid "<<expr<<" "<<expected<<" number\n"
           <<(hybrid?"theorem hybrid : model.hybrid = true := by native_decide\n"
                       "theorem quadraticGrowth : SuperCA.Growth.Quadratic (live initial) :=\n"
                       "  (SuperCA.Mix.outside dimensions valid hybrid).1\n"
                       "theorem counterexample (w : SuperCA.Program) : SuperCA.check initial w ≠ true :=\n"
                       "  (SuperCA.Mix.outside dimensions valid hybrid).2 w\n"
                       "theorem noLinear (T p : Nat) (hp : 0 < p) (k : Int) (nz : k ≠ 0) (cs : List Int) :\n"
                       "    Not (Signal.Periodic (Signal.linear k cs\n"
                       "      (Signal.cast (fun t => population initial t model))) T p) :=\n"
                       "  (irregular valid hybrid).noLinear _ everyPopulation T p hp k nz cs\n"
                       "#print axioms Generated.noLinear\n"
              :mixedChart?"theorem chart : model.hasChart = true := by native_decide\n"
                          "theorem quadraticGrowth : SuperCA.Growth.Quadratic (live initial) :=\n"
                          "  SuperCA.Mix.quadratic dimensions valid chart\n"
                          "#print axioms Generated.quadraticGrowth\n":"")
           <<(geometric?"theorem geometricGrowth : Sawtooth (live initial) := peaks valid\n"
                         "theorem noQuadraticGrowth : Not (SuperCA.Growth.Quadratic (live initial)) := geometricGrowth.notQuadratic\n"
                         "theorem memory : Ambiguous (live initial) := geometricGrowth.ambiguous\n"
                         "#print axioms Generated.memory\n":"")
           <<(linearGrowth()?"theorem linearGrowth : LinearBound (live initial) := linear valid\n"
                              "theorem noQuadraticGrowth : Not (SuperCA.Growth.Quadratic (live initial)) := notQuadratic valid\n"
                              "#print axioms Generated.linearGrowth\n":"")
           <<(fleet()?"theorem boundedGrowth : Bounded (live initial) := bounded valid\n"
                       "theorem noQuadraticGrowth : Not (SuperCA.Growth.Quadratic (live initial)) := notQuadratic valid\n"
                       "#print axioms Generated.boundedGrowth\n":"")
           <<"#print axioms Generated.everyCell\n#print axioms Generated."<<label<<"\nend Generated\n";
    }
};

Board canonical(const Board& b) {
    // Initial rectangles have been validated by the input layer.
    // Repack unsorted words and overlaps. No bounding box after t=0.
    I prev=-1;
    bool sorted=true;
    for(auto w:b) {
        if(w.k<bias || w.k>bias+4095*stride+63 || (w.k-bias)%stride>=64)
            throw std::invalid_argument("initial pattern outside 4096x4096");
        if(w.k<=prev || !w.bits) sorted=false;
        prev=w.k;
    }
    return sorted?b:pack(unpack(b));
}

// Discovery and SCV12 / SCE13 replay charge the same stored phase tables.
// Failed installations never mutate the destination.
static bool installMotion(Data& d,Proof& proof,int t,std::size_t budget) {
    const int L=proof.period;
    std::size_t extra=proof.deposit.capacity()*sizeof(Pt);
    for(auto& a:proof.stream)
        extra+=sizeof(a)+a.capacity()*sizeof(Pt);
    std::vector<Group> groups;
    for(auto& m:proof.groups) {
        Group g{m.delta,{}};
        g.phase.reserve(L);
        for(auto& s:m.phases) {
            g.phase.emplace_back(std::move(s));
            extra+=g.phase.back().bytes();
        }
        groups.push_back(std::move(g));
    }
    if(d.bytes>budget || extra>budget-d.bytes) return false;
    d.bytes+=extra;
    d.groups=std::move(groups);
    d.deposit=std::move(proof.deposit);
    d.drift=proof.drift;
    d.stream=std::move(proof.stream);
    d.stop=t; d.period=L; d.reason="certified";
    return true;
}

// Reconstruct the partition from the initial board, checkpoint and period.
// Also handle whole-pattern translations. They may overlap an earlier
// phase or have displacements outside the greedy velocity pool.
static std::shared_ptr<Data> replayMotion(Board b,std::istream& in,int limit,std::size_t budget,
                                          bool growing) {
    int t,p;
    recurrence::need(bool(in>>t>>p) && t>=0 && t<=limit && t<=10000000 &&
                     p>=1 && p<=10000000);
    if(growing) recurrence::need(p<=512);
    else {
        in>>std::ws;
        recurrence::need(in.eof() && !in.bad());
    }
    auto d=std::make_shared<Data>();
    Stepper step;
    auto save=[&]() {
        d->prefix.emplace_back(b);
        d->bytes+=d->prefix.back().bytes();
        if(d->bytes>budget) throw std::length_error("replay prefix exceeds budget");
        step.step(b);
    };
    for(int j=0;j<t;++j) save();
    if(p<=288 && p%4==0) {
        auto proof=certify(b,p);
        if(proof) {
            recurrence::need(growing==!proof->deposit.empty());
            recurrence::need(installMotion(*d,*proof,t,budget));
            if(growing) linear::compare(in,*d);
            return d;
        }
    }
    if(growing) {
        auto end=recurrence::evolve(b,p);
        auto extra=population(end)-population(b);
        recurrence::need(extra>0 && extra<=512 && recurrence::contains(end,b));
        emissions::prove(b,end,p,*d,budget);
        d->stop=t;
        linear::compare(in,*d);
        return d;
    }
    Group whole{};
    for(int j=0;j<p;++j) {
        whole.phase.emplace_back(b);
        d->bytes+=whole.phase.back().bytes();
        if(d->bytes>budget) throw std::length_error("replay period exceeds budget");
        step.step(b);
    }
    const auto& first=whole.phase.front().words;
    if(b!=first) whole.delta=recurrence::translation(first,b);
    d->groups.push_back(std::move(whole));
    d->period=p; d->stop=t; d->reason="certified";
    return d;
}

World replay(Board b,std::istream& in,int limit=50000,std::size_t budget=std::size_t(512)<<20) try {
    std::string tag;
    recurrence::need(bool(in>>tag));
    if(tag=="SCU14") {
        mixed::Certificate c(in);
        auto [hi,lo]=regions::split(canonical(b),{c.h,c.level,{}});
        recurrence::need(!hi.empty() && !lo.empty());
        std::istringstream first(c.a),second(c.b);
        auto u=replay(std::move(hi),first,limit,budget);
        recurrence::need(u.indexBytes()<=budget);
        auto v=replay(std::move(lo),second,limit,budget-u.indexBytes());
        auto result=mixed::assemble(u.p,v.p,c.h,c.level,budget);
        recurrence::need(bool(result));
        return World(result);
    }
    if(tag=="SCV12" || tag=="SCE13")
        return World(replayMotion(canonical(b),in,limit,budget,tag=="SCE13"));
    if(tag=="SCB3" || tag=="SCW5" || tag=="SCF6") {
        auto d=std::make_shared<Data>();
        bands::install(*d,bands::read(canonical(b),in,limit,budget,tag));
        return World(d);
    }
    std::optional<recurrence::Certificate> line;
    std::optional<regions::Certificate> area;
    if(tag=="SCR2" || tag=="SCL4" || tag=="SCM7" || tag=="SCT8" || tag=="SCP9" || tag=="SCJ10" || tag=="SCX11") area.emplace(in,tag);
    else line.emplace(in,tag);
    int base=area?area->base:line->base;
    if(base>limit) throw std::invalid_argument("certificate checkpoint exceeds limit");
    b=canonical(b);
    auto d=std::make_shared<Data>();
    Stepper step;
    for(int t=0;t<base;++t) {
        d->prefix.emplace_back(b);
        d->bytes+=d->prefix.back().bytes();
        if(d->bytes>budget) throw std::length_error("replay prefix exceeds budget");
        step.step(b);
    }
    if(area) {
        d->area=area->replay(b,in,budget-d->bytes);
        d->bytes+=d->area->bytes();
        d->reason=d->area->status();
    } else line->check(b,*d,budget);
    d->stop=base;
    return World(d);
} catch(const recurrence::Reject&) {
    throw std::runtime_error("REJECTED: could not validate the recurrence within budget");
}

World compileSingle(Board b,int limit,std::size_t budget) {
    if(limit<0 || limit>10000000) throw std::invalid_argument("limit out of range");
    b=canonical(b);
    auto d=std::make_shared<Data>();
    Stepper step;
    // Give common soups a chance to settle cheaply. Revisit the saved
    // checkpoints if the simple proofs fail. Charge only the prefix that
    // will survive a successful compilation, even when revisiting it.
    int nextProbe=0;
    std::size_t before=0;
    auto learn=[&](int now) {
        auto probe=[&](int t,std::size_t cost,bool streams) {
            const Board& state=t==now?b:d->prefix[t].words;
            Data candidate;
            if(!(streams && emissions::discover(state,candidate,budget-cost))
               && !recurrence::discover(state,candidate,budget-cost)) return false;
            while(int(d->prefix.size())>t) d->prefix.pop_back();
            candidate.prefix=std::move(d->prefix);
            candidate.stop=t;
            candidate.bytes+=cost;
            *d=std::move(candidate);
            return true;
        };
        while(nextProbe<=now) {
            int t=nextProbe;
            // A sparse phase often exposes a shorter emission period.
            int best=t;
            I low=t==now?population(b):d->prefix[t].count;
            std::size_t bestCost=before,cost=before;
            for(int j=std::max(0,t-63);j<t;++j) {
                if(d->prefix[j].count<low) {
                    best=j; low=d->prefix[j].count; bestCost=cost;
                }
                cost+=d->prefix[j].bytes();
            }
            if(best!=t && probe(best,bestCost,false)) return true;
            if(probe(t,cost,t%1024==0)) return true;
            nextProbe+=64;
            if(t<now) before=cost+d->prefix[t].bytes();
        }
        if(now%64!=0 && probe(now,d->bytes,true)) return true;
        return false;
    };
    for(int t=0;;++t) {
        if(t>=16 && (t%64==0 || t==limit) && regions::discover(*d,budget)) return World(d);
        if(t%512==0 || t==limit) {
            // Try 8 too: at certain phases a greedy match at 12 or 24 can
            // mistake a glider's cell for a cell of a different glider.
            for(int L:{12,8,24,120,288}) {
                if(L==288 && t%4096 && t!=limit) continue;
                auto proof=certify(b,L);
                if(!proof) continue;
                if(!installMotion(*d,*proof,t,budget)) continue;
                return World(d);
            }
            // Exact whole-board loops of other periods need no ship model.
            // Search up to 1024 steps back, or the full prefix at LIMIT.
            const int begin=t==limit?0:std::max(t-1024,0);
            for(int j=t-1;j>=begin;--j) if(d->prefix[j].words==b) {
                d->period=t-j; d->stop=j; d->loop=true;
                d->reason="certified"; return World(d);
            }
        }
        Plane snap(b);
        if(snap.bytes()>budget-d->bytes && t%64 && regions::discover(*d,budget)) return World(d);
        if((t==limit || (t>=8192 && t%64==0) || snap.bytes()>budget-d->bytes ||
            (t==0 && population(b)<=512)) && learn(t)) return World(d);
        if((t==limit || snap.bytes()>budget-d->bytes) && bands::deep(*d,b,limit,budget))
            return World(d);
        if(snap.bytes()>budget-d->bytes) {
            if(!t) throw std::length_error("budget cannot hold generation 0");
            d->reason="memory_limit"; break;
        }
        d->bytes+=snap.bytes();
        if(t+64==nextProbe) before=d->bytes;
        d->prefix.push_back(std::move(snap));
        d->stop=t;
        if(t==limit) { d->reason="generation_limit"; break; }
        step.step(b);
    }
    return World(d);
}

World compile(Board b,int limit=50000,std::size_t budget=std::size_t(512)<<20) {
    if(limit<0 || limit>10000000) throw std::invalid_argument("limit out of range");
    b=canonical(b);
    auto child=[](const Board& part,int end,std::size_t room) {
        return compileSingle(part,end,room).p;
    };
    if(auto d=mixed::discover(b,limit,budget,child)) return World(d);
    return compileSingle(std::move(b),limit,budget);
}
} // namespace life64

#ifndef LIFE64_NO_MAIN
namespace life64 {

void require(bool v,const std::string& label) {
    if(!v) throw std::runtime_error("check failed: "+label);
}
// Verify every live site of the reference plus the exact population.
// Selftest also compares all emitted coordinates, including multiplicity.
void checkFast(const Frame& f,const Board& b) {
    if(f.population()!=population(b)) throw std::runtime_error("population mismatch");
    for(auto w:b) {
        int x=int(((w.k&(stride-1))-bias)*64),y=int(w.k>>32);
        for(U u=w.bits;u;u&=u-1)
            if(!f.at(x+std::countr_zero(u),y)) throw std::runtime_error("missing live cell");
    }
}
constexpr U last=UINT64_MAX;
struct Record {
    int stop=0,period=0,growth=0,checks=0;
    std::size_t bytes=0;
    std::string status,pop;
    int center=-1;
};
Record sample(U seed,int limit,int verify,Size size={}) {
    auto b=randomSoup(seed,size);
    auto w=compile(b,limit);
    Record r;
    r.stop=w.checkpoint(); r.period=w.period(); r.bytes=w.indexBytes();
    r.growth=int(w.growth()); r.status=w.status();
    if(w.covers(last)) {
        auto f=w[last];
        r.pop=decimal(f.population()); r.center=f.at(size.center().x,size.center().y);
    }
    if(verify) {
        Stepper st;
        int end=r.stop+(w.certified()?verify:0);
        for(int j=0;j<=end;++j) {
            if(j==0 || j==r.stop/2 || j==r.stop-1 || j==r.stop ||
               j==r.stop+1 || j==r.stop+r.period-1 || j==r.stop+r.period ||
               j==r.stop+verify/2 || j==end) {
                checkFast(w[j],b);
                ++r.checks;
            }
            if(j<end) st.step(b);
        }
    }
    return r;
}
void bench(U first,int count,int limit,int jobs,int verify,Size size={}) {
    if(first>last-U(count-1)) throw std::runtime_error("seed overflow");
    auto start=std::chrono::steady_clock::now();
    std::vector<Record> rows(count);
    std::atomic<int> next{0};
    std::mutex lock;
    std::exception_ptr failed;
    std::vector<std::jthread> threads;
    for(int i=0;i<jobs;++i) threads.emplace_back([&]{
        try {
            for(;;) {
                int n=next.fetch_add(1);
                if(n>=count) break;
                rows[n]=sample(first+n,limit,verify,size);
            }
        } catch(...) {
            std::lock_guard guard(lock);
            failed=std::current_exception(); next.store(count);
        }
    });
    for(auto& th:threads) th.join();
    if(failed) std::rethrow_exception(failed);
    auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    int ok=0,trails=0,checks=0;
    std::cout<<"seed,status,checkpoint,proof_period,deposit_per_period,index_bytes,pop_max,center_max,frames_checked\n";
    for(int n=0;n<count;++n) {
        auto& r=rows[n];
        ok+=!r.pop.empty(); trails+=r.growth!=0; checks+=r.checks;
        std::cout<<first+n<<','<<r.status<<','<<r.stop<<','<<r.period<<','<<r.growth<<','
                 <<r.bytes<<','<<r.pop<<','<<r.center<<','<<r.checks<<'\n';
    }
    std::cerr<<"certified="<<ok<<"/"<<count<<" trails="<<trails<<" checks="<<checks
             <<" verify_horizon="<<verify<<" jobs="<<jobs<<" seconds="<<elapsed<<'\n';
}

// Independent cell-by-cell B3/S23 oracle, deliberately separate from Stepper.
using XY=std::pair<int,int>;
using Set=std::set<XY>;
Set unpackSet(const Board& b) {
    Set a;
    for(auto p:unpack(b)) a.emplace(p.x,p.y);
    return a;
}
Set slow(const Set& a) {
    std::map<XY,int> n;
    for(auto [x,y]:a) for(int j=-1;j<=1;++j) for(int i=-1;i<=1;++i)
        if(i||j) ++n[{x+i,y+j}];
    Set z;
    for(auto [p,k]:n) if(k==3||(k==2&&a.contains(p))) z.insert(p);
    return z;
}
int fullChecks=0;
void checkFrame(const Frame& f,const Board& b) {
    checkFast(f,b);
    std::vector<Pt> v;
    f.forEach([&](Wide x,Wide y) {
        require(x==int(x)&&y==int(y),"small coordinates");
        v.push_back({int(x),int(y)});
    });
    require(I(v.size())==population(b) && pack(v)==b,"complete coordinate set");
    ++fullChecks;
}
void checkWindow(const Frame& f,Wide x,Wide y,int w,int h) {
    auto pic=f.render(x,y,w,h);
    for(int j=0;j<h;++j) for(int i=0;i<w;++i)
        if((pic[j][i]=='O')!=f.at(x+i,y+j)) throw std::runtime_error("window mismatch");
}
// Read the compact dump independently. For every repeated run check its
// first, middle and last points, even if there are 10^17 copies.
void checkDump(const Frame& f) {
    std::stringstream in;
    f.dump(in);
    std::string tag,s,x,y;
    unsigned version,blocks;
    in>>tag>>version>>blocks>>s;
    require(tag=="LIFE64"&&version==1&&coordinate(s)==f.population(),"dump header");
    Wide pop=0;
    for(unsigned i=0;i<blocks;++i) {
        U copies; int dx,dy,n;
        in>>tag>>x>>y>>copies>>dx>>dy>>n;
        require(bool(in)&&tag=="BLOCK"&&copies&&n>0,"dump block");
        Wide ox=coordinate(x),oy=coordinate(y);
        pop+=Wide(copies)*n;
        for(int k=0;k<n;++k) {
            int px,py; in>>px>>py;
            require(bool(in),"dump point");
            for(U j:{U(0),copies/2,copies-1})
                require(f.at(ox+px+Wide(j)*dx,oy+py+Wide(j)*dy),"dump membership");
            if(k==0 && copies>1)
                for(U j:{U(0),copies/2,copies-1})
                    checkWindow(f,ox+px+Wide(j)*dx-37,oy+py+Wide(j)*dy-32,80,69);
        }
    }
    require(pop==f.population()&&!(in>>tag),"dump count");
}
Board pattern(std::vector<std::string> rows,int x=0,int y=0,int sx=1,int sy=1,bool flip=false) {
    std::vector<Pt> pts;
    for(int j=0;j<int(rows.size());++j) for(int i=0;i<int(rows[j].size());++i)
        if(rows[j][i]=='O') pts.push_back({x+sx*(flip?j:i),y+sy*(flip?i:j)});
    return pack(pts);
}
void movingTests() {
    Stepper st;
    bool beyond=false;
    for(int sx:{1,-1}) for(int sy:{1,-1}) for(bool flip:{true,false}) {
        for(auto ship:{std::vector<std::string>{".O.","..O","OOO"},
                       std::vector<std::string>{".O..O","O....","O...O","OOOO."}}) {
            Board b=pattern(ship,32,32,sx,sy,flip);
            auto w=compile(b,0);
            require(w.certified(),"isolated ship");
            Board after=b;
            for(int i=0;i<4;++i) st.step(after);
            Pt v=unpack(after)[0]-unpack(b)[0];
            require(v!=Pt{},"ship velocity");
            for(int phase=0;phase<4;++phase) {
                U t=last-3+phase;
                auto f=w[t];
                Wide x=Wide(t/4)*v.x,y=Wide(t/4)*v.y;
                require(f.population()==population(b),"ship count");
                for(Pt p:unpack(b)) {
                    require(f.at(x+p.x,y+p.y),"extreme coordinate");
                    beyond|=(x+p.x>INT64_MAX||y+p.y>INT64_MAX);
                }
                auto pic=f.render(x+24,y+24,16,16);
                for(int j=0;j<16;++j) for(int i=0;i<16;++i)
                    require((pic[j][i]=='O')==at(b,{i+24,j+24}),"translated ship window");
                st.step(b);
            }
        }
    }
    require(beyond,"tested path past INT64_MAX");
    auto a=unpack(pattern({".O.","..O","OOO"},1,1));
    auto c=unpack(pattern({".O.","..O","OOO"},61,61,-1,-1));
    a.insert(a.end(),c.begin(),c.end());
    auto facing=pack(a);
    auto early=compile(facing,0);
    require(!early.covers(120),"future collision rejected");
    auto w=compile(facing,1024);
    require(w.certified(),"post-collision result");
    for(int i=0;i<256;++i) {checkFrame(w[i],facing); st.step(facing);}
}
// Standard Gosper glider gun fixture, LifeWiki, B3/S23.
// https://conwaylife.com/wiki/Gosper_glider_gun
Board gun(int sx=1,int sy=1) {
    return pattern({
        "........................O",
        "......................O.O",
        "............OO......OO............OO",
        "...........O...O....OO............OO",
        "OO........O.....O...OO",
        "OO........O...O.OO....O.O",
        "..........O.....O.......O",
        "...........O...O",
        "............OO"
    },sx>0?0:63,sy>0?0:63,sx,sy);
}
void growthTests() {
    Stepper st;
    for(int sx:{1,-1}) for(int sy:{1,-1}) {
        Board b=gun(sx,sy);
        auto w=compile(b,0);
        require(w.certified()&&w.growth()==20&&w.period()==120,"gun stream");
        Set scalar=unpackSet(b);
        for(int t=0;t<=2400;++t) {
            if(t<=120) {
                require(unpackSet(b)==scalar,"gun scalar");
                scalar=slow(scalar);
            }
            if(t<=360 || t%103==0 || t==2400) checkFrame(w[t],b);
            st.step(b);
        }
        checkDump(w[last]); checkWindow(w[last],-128,-128,288,288);
    }
    auto b=randomSoup(9553);
    auto w=compile(b);
    require(w.growth()==32&&w.period()==288,"stationary deposits");
    U equivalent=U(w.checkpoint())+(last-w.checkpoint())%288;
    for(int t=0;t<=50000;++t) {
        if(t%1031==0 || (t>=4094&&t<=4700) || t==50000) checkFrame(w[t],b);
        if(U(t)==equivalent)
            require(w[last].population()==population(b)+Wide((last-equivalent)/288)*32,
                    "trail population at maximum time");
        st.step(b);
    }
    checkDump(w[last]); checkWindow(w[last],-300,-300,640,640);
    require(w[last].population()==Wide(2049638230412172936ULL),"9553 regression");
    auto other=compile(randomSoup(18428));
    require(other.certified()&&!other.growth()&&other[last].population()==474,"18428 grouping");
}
void testInitialSizes() {
    for(Size size:{Size{1,1},Size{1,78},Size{5,3},Size{63,2},Size{64,64},
                   Size{65,7},Size{127,5},Size{129,10},Size{4096,1},Size{1,4096}}) {
        U seed=9553;
        auto b=randomSoup(seed,size);
        std::mt19937_64 rng(seed);
        std::ostringstream text;
        Initial{b,size}.write(text);
        std::istringstream in(text.str());
        require(Initial::read(in,size).cells==b,"size round-trip");
        require(text.str().size()==std::size_t((size.width+1)*size.height),"size output");
        for(int y=0;y<size.height;++y) for(int x=0;x<size.width;x+=64) {
            U v=rng();
            for(int j=0;j<64 && x+j<size.width;++j)
                require(at(b,{x+j,y})==bool((v>>j)&1),"random layout");
        }
        for(auto p:unpack(b)) require(p.x>=0 && p.x<size.width && p.y>=0 && p.y<size.height,"tail bits");
        require(parseSize(size.str())==size,"parse size");
        if(size.width<=129 && size.height<=78) {
            auto ref=unpackSet(b);
            auto w=compile(b,17);
            for(int t=0;t<=17;++t) {
                auto f=w[t];
                require(f.population()==Wide(ref.size()),"sized direct count");
                for(auto [x,y]:ref) require(f.at(x,y),"sized direct cells");
                ref=slow(ref);
            }
        }
    }
    require(randomSoup(9553)==randomSoup(9553,64,64),"legacy seed");
    require(parseSize("35")==Size{35,35},"square shorthand");
    for(std::string bad:{"","0","-2","5x","x2","5x0","4097","1x4097","5x3x2"}) {
        bool rejected=false;
        try {(void)parseSize(bad);} catch(const std::exception&) {rejected=true;}
        require(rejected,"invalid size");
    }
    for(std::string bad:{"","...",".. ..", "X.. ...","... ...."}) {
        bool rejected=false;
        try {std::istringstream doc(bad);(void)Initial::read(doc,Size{3,2});}
        catch(const std::exception&) {rejected=true;}
        require(rejected,"invalid initial");
    }
    for(Wide n:{std::numeric_limits<Wide>::min(),std::numeric_limits<Wide>::max()})
        require(coordinate(decimal(n))==n,"signed boundary");
    for(auto text:{"170141183460469231731687303715884105728","-170141183460469231731687303715884105729"}) {
        bool rejected=false;
        try {(void)coordinate(text);} catch(const std::invalid_argument&) {rejected=true;}
        require(rejected,"invalid signed coordinate");
    }
    std::istringstream row("OOO");
    auto line=compile(Initial::read(row,Size{3,1}).cells);
    require(line[1].at(1,-1) && line[last].at(1,1),"infinite plane outside initial size");
}

void testBigTime() {
    Big boundary=Big(last)+1;
    require(boundary==Big::time("18446744073709551616"),"uint64 successor");
    for(auto s:{"","+1","-0","1.0","13x"," 1","18446744073709551616!"}) {
        bool rejected=false;
        try {(void)Big::time(s);} catch(const std::invalid_argument&) {rejected=true;}
        require(rejected,"invalid arbitrary time");
    }
    for(auto n:{std::numeric_limits<Wide>::min(),Wide(0),std::numeric_limits<Wide>::max()})
        require(Big::parse(decimal(n))==Big(n) && decimal(Big(n))==decimal(n),"wide conversion");
    Big huge=Big::time("1"+std::string(100,'0'));
    Big q=huge/4;
    require(q==Big::parse("+025"+std::string(98,'0')) && q*4==huge,"decimal division");
    require((huge+1)%(I(-5))==1 && (-huge-1)%5==-1 && (-huge)/(-4)==q,"signed division");
    auto ship=compile(pack({{1,0},{2,1},{0,2},{1,2},{2,2}}),256);
    constexpr Wide top=Wide(1)<<64;
    constexpr __uint128_t largest=~__uint128_t(0);
    static_assert(std::is_same_v<decltype(ship[top]),BigFrame>);
    static_assert(std::is_same_v<decltype(ship[largest]),BigFrame>);
    static_assert(std::is_same_v<decltype(ship[0]),Frame>);
    static_assert(std::is_same_v<decltype(ship[last]),Frame>);
    static_assert(std::is_same_v<decltype(ship["0"]),BigFrame>);
    require(decimal(largest)=="340282366920938463463374607431768211455" &&
            Big(largest)==boundary*boundary-1,"unsigned 128-bit conversion");
    require(ship.covers(top) && ship[top].at(top/4+1,top/4),"signed 128-bit indexing");
    require(ship.covers(largest) && ship[largest-3].at(largest/4+1,largest/4),
            "unsigned 128-bit indexing");
    require(ship.covers("18446744073709551616") &&
            ship["18446744073709551616"].at(top/4+1,top/4) &&
            ship[decimal(huge)].at(q+1,q),"decimal time indexing");
    auto f=ship[huge];
    require(f.population()==5 && f.at(q+1,q) && !f.at(q,q),"remote glider");
    require(f.render(q,q,3,3)==std::vector<std::string>{".O.","..O","OOO"},"remote viewport");
    int count=0;
    f.forEach([&](const Big& x,const Big& y){require(f.at(x,y),"remote export");++count;});
    require(count==5,"remote enumeration");
    require(!ship.covers(Big(-1)) && !ship.covers(-1) && !ship.covers(Wide(-1)),"negative time");
    try {(void)ship[-1]; require(false,"accepted negative int");} catch(const std::invalid_argument&) {}
    try {(void)ship[Wide(-1)]; require(false,"accepted negative Wide");} catch(const std::invalid_argument&) {}
    bool rejected=false;
    try {(void)ship[Big(-1)];} catch(const std::invalid_argument&) {rejected=true;}
    require(rejected,"negative generation");
    auto later=compile(randomSoup(1),2);
    require(!later.covers(huge) && later.covers(Big(2)) && !later.covers(top) &&
            !later.covers(__uint128_t(top)) && !later.covers("18446744073709551616"),"big unknown");
    rejected=false;
    try {(void)later[huge];} catch(const Unknown&) {rejected=true;}
    require(rejected,"big missing frame");
}

int selftest() {
    testInitialSizes();
    testBigTime();
    Stepper st;
    for(int seed:{0,1,7,341,286,3705}) {
        auto b=randomSoup(seed);
        Set scalar=unpackSet(b);
        auto w=compile(b);
        require(w.certified(),"sample proof");
        for(int j=0;j<=w.checkpoint()+320;++j) {
            if(j<40) {
                require(unpackSet(b)==scalar,"independent scalar");
                scalar=slow(scalar);
            }
            if(j<40 || j%97==0 || j>=w.checkpoint()-1) checkFrame(w[j],b);
            st.step(b);
        }
        checkDump(w[last]);
    }
    auto unknown=compile(randomSoup(1),2);
    require(unknown.covers(2)&&!unknown.covers(3),"unknown horizon");
    bool caught=false;
    try {(void)unknown[last];} catch(const Unknown&) {caught=true;}
    require(caught,"unknown exception");
    auto tight=compile(randomSoup(4),50000,12000);
    require(tight.status()=="memory_limit"&&!tight.covers(last),"index budget");
    auto dead=compile({},0)[last];
    require(dead.population()==0&&!dead.at(0,0),"empty, owning frame");
    checkDump(dead);
    auto blink=compile(pack({{15,15},{16,15},{17,15}}),0);
    require(!blink[last].at(15,15)&&blink[last-1].at(15,15),"oscillator");
    auto edge=blink[last];
    require(!edge.at(std::numeric_limits<Wide>::min(),0),"extreme negative");
    require(edge.render(std::numeric_limits<Wide>::max(),0,4,1)[0]=="....","extreme viewport");
    movingTests();
    growthTests();
    std::cout<<"PASS "<<fullChecks<<" complete frames, 724 scalar generations, "
             <<"16 ship transforms, delayed collision, 4 guns, trail, export, "
             <<"negative and >int64 coordinates, uint64 max, 10^100, memory and unknown\n";
    return 0;
}

// Timings are averages over a fixed series of pseudorandom times. Build
// time and generation of the timed inputs are outside the query loops.
// Interior points sample the original 64x64 window, not the entire plane.
void timing(const Board& b,int limit,int n) {
    using Clock=std::chrono::steady_clock;
    auto start=Clock::now();
    auto w=compile(b,limit);
    auto built=Clock::now();
    std::cout<<"build_ms="<<std::chrono::duration<double,std::milli>(built-start).count()
             <<" index_bytes="<<w.indexBytes()<<" proof_period="<<w.period()<<"\n";
    if(!w.certified()) throw Unknown();
    std::mt19937_64 rng(341);
    struct Query { U t; int x,y; };
    std::vector<Query> q;
    q.reserve(n);
    for(int i=0;i<n;++i) q.push_back({rng(),int(rng()%64),int(rng()%64)});
    auto measure=[&](const char* label,auto op) {
        auto t=Clock::now();
        U sum=0;
        for(auto a:q) sum+=U(op(a));
        double ns=std::chrono::duration<double,std::nano>(Clock::now()-t).count();
        std::cout<<label<<"_ns="<<ns/n<<" n="<<n<<" checksum="<<sum<<"\n";
    };
    measure("frame_pop",[&](Query a){return w[a.t].population();});
    measure("frame_at",[&](Query a){return w[a.t].at(a.x,a.y);});
    if(w.checkpoint()) {
        for(auto& a:q) a.t%=U(w.checkpoint());
        measure("prefix_frame_at",[&](Query a){return w[a.t].at(a.x,a.y);});
    }
    // Measure production of a viewport, including allocation, no console I/O.
    U total=0;
    constexpr int frames=100;
    U t=last;
    start=Clock::now();
    for(int i=0;i<frames;++i) {
        auto rows=w[t-i].render(-928,-508,1920,1080);
        total+=rows[540][960]=='O';
    }
    auto elapsed=std::chrono::duration<double,std::micro>(Clock::now()-start).count();
    std::cout<<"render_1920x1080_us="<<elapsed/frames<<" n="<<frames<<" checksum="<<total<<"\n";
}
// Parse short times without allocating a big integer. Large coordinates
// also select the Big frame, even when the generation itself is small.
template<class F> void withTime(std::string_view raw,bool largeCoordinate,F&& use) {
    U t=0;
    auto [end,err]=std::from_chars(raw.data(),raw.data()+raw.size(),t);
    if(!largeCoordinate && err==std::errc() && end==raw.data()+raw.size()) use(t);
    else use(Big::time(raw));
}

template<class Tick> auto position(const std::string& raw) {
    if constexpr(std::is_same_v<Tick,Big>) return Big::parse(raw);
    else return coordinate(raw);
}

template<class Tick> void printWindow(const World& w,const Tick& t,
                                      const std::string& x,const std::string& y,
                                      const char* cols,const char* rows) {
    int width=bounded(cols,65536,1),height=bounded(rows,65536,1);
    if(I(width)*height>67108864) throw std::invalid_argument("window over 64 Mi cells");
    for(const auto& row:w[t].render(position<Tick>(x),position<Tick>(y),width,height))
        std::cout<<row<<'\n';
}

int stream(const World& w) {
    std::string line;
    int result=0;
    while(std::getline(std::cin,line)) {
        std::istringstream in(line);
        std::string s,x,y,width,height,more;
        if(!(in>>s)) continue;
        bool cell=bool(in>>x),window=false;
        if(cell) {
            if(!(in>>y) || ((window=bool(in>>width)) && (!(in>>height) || (in>>more))))
                throw std::invalid_argument("expected T, T X Y or T X Y W H");
        }
        withTime(s,x.size()>38 || y.size()>38,[&]<class Tick>(const Tick& t){
            if(!w.covers(t)) {std::cout<<"UNKNOWN\n";result=3;}
            else if(!cell) std::cout<<decimal(w[t].population())<<'\n';
            else if(window) printWindow(w,t,x,y,width.c_str(),height.c_str());
            else std::cout<<w[t].at(position<Tick>(x),position<Tick>(y))<<'\n';
        });
        std::cout.flush();
    }
    return result;
}

void usage(){
    std::cerr<<"superca solve SIZE [INPUT [LIMIT [T ...]]]  (defaults: seed 0, 50000, times 0 and UINT64_MAX)\n"
        "superca initial INPUT [--size SIZE]  (print the initial rectangle)\n"
        "SIZE = WIDTHxHEIGHT or N for an NxN square, each side 1..4096.\n"
        "Add --size SIZE to other commands to set random or required file dimensions.\n"
        "life64 selftest\n"
        "life64 speed INPUT LIMIT COUNT\n"
        "life64 stream INPUT LIMIT  (read T, T X Y or T X Y W H per line)\n"
        "life64 info INPUT LIMIT T [T ...]\n"
        "life64 proof INPUT LIMIT  (write a recurrence or region certificate to stdout)\n"
        "life64 lean INPUT LIMIT [T]   (generate a Lean 4 proof driver for supported certificates)\n"
        "life64 verify INPUT LIMIT PROOF [T ...]  (replay without discovery)\n"
        "life64 at INPUT LIMIT T X Y [X Y ...]\n"
        "life64 view INPUT LIMIT T X Y W H\n"
        "life64 dump INPUT LIMIT T\n"
        "life64 cells INPUT LIMIT T MAX_CELLS\n"
        "life64 bench FIRST_SEED COUNT LIMIT JOBS VERIFY_HORIZON\n"
        "INPUT is a seed, file:PATH (default 64x64) or pattern:PATH (auto size).\n"
        "T is an arbitrary nonnegative decimal integer. X and Y are signed integers.\n"
        "LIMIT bounds the prefix search, not T. Unknown exits with code 3.\n";
}
int run(int argc,char** argv) {
    if(argc<2) {usage();return 2;}
    std::vector<std::string> args{argv[0]};
    std::optional<Size> extent;
    for(int i=1;i<argc;++i) {
        std::string arg=argv[i];
        if(arg=="--size" || arg.starts_with("--size=")) {
            if(extent) throw std::invalid_argument("initial size specified twice");
            if(arg=="--size") {
                if(++i>=argc) throw std::invalid_argument("missing size after --size");
                extent=parseSize(argv[i]);
            } else extent=parseSize(arg.substr(7));
        } else args.push_back(std::move(arg));
    }
    if(args.size()<2) {usage();return 2;}
    if(args[1]=="solve") {
        if(!extent) {
            if(args.size()<3) {usage();return 2;}
            extent=parseSize(args[2]);
            args.erase(args.begin()+2);
        }
        args[1]="info";
        if(args.size()==2) args.push_back("0");
        if(args.size()==3) args.push_back("50000");
        if(args.size()==4) {args.push_back("0");args.push_back(std::to_string(last));}
    }
    std::vector<char*> ptrs;
    for(auto& a:args) ptrs.push_back(a.data());
    argc=int(ptrs.size()); argv=ptrs.data();
    std::string cmd=argv[1];
    if(cmd=="initial" && argc==3) {
        Initial::load(argv[2],extent).write(std::cout);
        return 0;
    }
    if(cmd=="selftest" && extent) throw std::invalid_argument("selftest has its own size cases");
    if(cmd=="selftest"&&argc==2) return selftest();
    if(cmd=="bench"&&argc==7) {
        bench(number(argv[2]),bounded(argv[3],100000,1),bounded(argv[4],10000000),
              bounded(argv[5],64,1),bounded(argv[6],1000000),extent.value_or(Size{})); return 0;
    }
    if(!((cmd=="speed"&&argc==5)||(cmd=="stream"&&argc==4)||
         (cmd=="proof"&&argc==4)||(cmd=="lean"&&(argc==4||argc==5))||
         (cmd=="verify"&&argc>=5)||
         (cmd=="info"&&argc>=5)||(cmd=="at"&&argc>=7&&argc%2==1)||
         (cmd=="view"&&argc==9)||(cmd=="dump"&&argc==5)||(cmd=="cells"&&argc==6))) {
        usage(); return 2;
    }
    auto input=Initial::load(argv[2],extent);
    auto b=std::move(input.cells);
    auto center=extent.value_or(Size{}).center();
    int limit=bounded(argv[3],10000000);
    if(cmd=="speed") {timing(b,limit,bounded(argv[4],10000000,1));return 0;}
    if(cmd=="verify") {
        std::ifstream in(argv[4]);
        if(!in) throw std::runtime_error("cannot open certificate");
        auto w=replay(b,in,limit);
        std::cout<<"VERIFIED "<<w.description()<<'\n';
        for(int i=5;i<argc;++i) {
            withTime(argv[i],false,[&](const auto& t){
                auto f=w[t];
                std::cout<<t<<" population="<<decimal(f.population())<<'\n';
            });
        }
        return 0;
    }
    auto w=compile(b,limit);
    if(cmd=="lean") {
        if(!w.area() && !w.band() && !w.fleet() && !w.linearGrowth() && !w.program() && !w.composite()) {
            std::cerr<<"No Lean certificate: "<<w.status()<<'\n';
            return 3;
        }
        std::optional<Big> target;
        if(argc==5) target=Big::time(argv[4]);
        w.writeLean(std::cout,input.size,std::move(target));
        return 0;
    }
    if(cmd=="proof") {
        if(w.composite()) {
            w.composite()->write(std::cout);
            return 0;
        }
        if(w.band()) {
            w.band()->write(std::cout);
            return 0;
        }
        if(w.area()) {
            w.area()->write(std::cout,w.checkpoint());
            return 0;
        }
        if(w.fleet()) {
            w.writeFleet(std::cout);
            return 0;
        }
        if(w.linearGrowth()) {
            w.writeLinear(std::cout);
            return 0;
        }
        if(!w.program()) {
            std::cerr<<"No exportable certificate: "<<w.status()<<'\n';
            return 3;
        }
        w.program()->write(std::cout,w.checkpoint());
        return 0;
    }
    if(extent) std::cerr<<"initial_size="<<input.size.str()<<" center=("<<center.x<<','<<center.y<<") ";
    std::cerr<<"status="<<w.status()<<" checkpoint="<<w.checkpoint()
             <<" proof_period="<<w.period()<<" deposit="<<w.growth()
             <<" streams="<<w.streamCount()<<" index_bytes="<<w.indexBytes()<<'\n';
    if(w.program() || w.area() || w.band() || w.composite()) std::cerr<<w.description()<<'\n';
    if(cmd=="stream") return stream(w);
    if(cmd=="info") {
        int code=0;
        for(int i=4;i<argc;++i) {
            withTime(argv[i],false,[&](const auto& t){
                if(!w.covers(t)) {std::cout<<t<<" UNKNOWN\n";code=3;return;}
                auto f=w[t];
                std::cout<<t<<" population="<<decimal(f.population())<<" groups="<<f.groups()
                         <<" center="<<f.at(center.x,center.y)<<'\n';
            });
        }
        return code;
    }
    bool largePosition=false;
    if(cmd=="view" || cmd=="at")
        for(int i=5;i<(cmd=="view"?7:argc);++i) largePosition|=args[i].size()>38;
    withTime(argv[4],largePosition,[&]<class Tick>(const Tick& t) {
        if(cmd=="view") return printWindow(w,t,args[5],args[6],argv[7],argv[8]);
        auto f=w[t];
        if(cmd=="at") {
            for(int i=5;i<argc;i+=2)
                std::cout<<f.at(position<Tick>(args[i]),position<Tick>(args[i+1]))<<'\n';
        } else if(cmd=="dump") f.dump(std::cout);
        else if(cmd=="cells") {
            if(f.population()>number(argv[5])) throw std::length_error("population exceeds MAX_CELLS, use dump");
            f.forEach([](const auto& x,const auto& y){std::cout<<decimal(x)<<" "<<decimal(y)<<'\n';});
        }
    });
    return 0;
}
} // namespace life64
int main(int argc,char** argv) try {
    std::ios::sync_with_stdio(false);
    return life64::run(argc,argv);
} catch(const life64::Unknown& e) {
    std::cerr<<e.what()<<'\n'; return 3;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n'; return 1;
}
#endif
