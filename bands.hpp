// A two-level insertion grammar for moving sources which emit growing
// families. Included in namespace life64, after regions.hpp.
#pragma once
namespace bands {
using recurrence::Reject;
using recurrence::need;
using regions::Term;
using regions::TermOf;
using regions::VecOf;
using regions::Polynomial;
using regions::scaled;
using regions::scale;
using regions::wide;
using regions::Vec;
using regions::det;
using regions::inside;
using regions::floorDiv;

constexpr int halo=2; // the diameter of a Moore neighborhood, in tiles
constexpr int maxSpeed=131072;
constexpr int maxCuts=8;
constexpr int maxAddress=32000000;
#include "bend.hpp"

// lo and hi are successive velocities in an ordered one-dimensional
// family. Between them a motif of width hi-lo is inserted once per cycle.
// Extra copies at cycle zero give a common translation to an entire patch.
struct Gap {
    int lo,hi,cut,extra;
    int width() const {return hi-lo;}
    int end() const {return cut+width()+extra;}
    template<class Z> Z project(Z i,Z n) const {
        Z t=i-lo*n;
        // The caller has excluded t < cut.
        return cut+(t-cut)%width();
    }
};

struct Strand {
    int speed=0,step=0,bonus=0;
    bool grows() const {return step!=0;}
};

struct Road {
    std::vector<Gap> gaps;
    int fixed=0; // speed in the absence of gaps
    template<class Z> Z project(Z i,Z n) const {
        for(const Gap& g:gaps) {
            if(i<g.cut+n*g.lo) return i-n*g.lo;
            if(i<g.end()+n*g.hi) return g.project(i,n);
        }
        return i-n*(gaps.empty()?fixed:gaps.back().hi);
    }
    bool source(int i,Strand& s) const {
        for(const Gap& g:gaps) {
            if(i<g.cut) {s={g.lo};return true;}
            if(i<g.end()) {
                if(i>=g.cut+g.width()) return false;
                s={g.lo,g.width(),(g.end()-1-i)/g.width()};
                return true;
            }
        }
        s={gaps.empty()?fixed:gaps.back().hi};
        return true;
    }
    void validate(Pt axis,int p,int ageSkew) const {
        auto check=[&](int k) {
            need(k>=-p && k<=p);
            need(std::abs(I(axis.x)*k)<=p && std::abs(I(axis.y)*k)<=p);
        };
        check(fixed);
        need(gaps.size()<=maxCuts);
        const Gap* prev=nullptr;
        for(const Gap& g:gaps) {
            check(g.lo);check(g.hi);
            need(g.lo<g.hi && -maxAddress<=g.cut && g.cut<=maxAddress);
            int margin=halo+ageSkew*std::max({0,g.lo,-g.hi});
            need(g.extra==margin && g.extra<=16*g.width());
            if(prev) need(prev->hi==g.lo && prev->end()<=g.cut);
            prev=&g;
        }
    }
};

// The regular tile may be oblique, non-unimodular and either handed.
struct Grid {
    Pt u{},v{};
    I d=0;
    int orientation=1;
    void init(int p) {
        need(inside(u,p) && inside(v,p));
        d=det(u,v);
        orientation=d<0?-1:1;
        d=std::abs(d);
        need(d>0 && d>=regions::l1(u) && d>=regions::l1(v));
    }
    std::pair<int,int> tile(Pt p) const {
        return {int(floorDiv(orientation*det(p,v),d)),int(floorDiv(orientation*det(u,p),d))};
    }
};

#include "fork.hpp"
struct Source {
    Strand x,y;
    // Middle keys generate successive slabs aged n, n-1, ..., 0.
    // An overlap key generates an extra slab of age n+1.
    bool middle=false,young=false;
    int eps=0;
    void add(Polynomial& f) const {
        if(middle) {
            if(y.grows()) {
                f.base+=(eps+1)*(eps+2)/2+(eps+1)*y.bonus;
                f.first+=eps+2+y.bonus;
                ++f.second;
            } else {f.base+=eps+1;++f.first;}
        } else {
            int a=1+x.bonus,b=x.grows(),c=1+y.bonus,d=!young && y.grows();
            f.base+=a*c;
            f.first+=a*d+b*c+b*d;
            f.second+=2*b*d;
        }
    }
};

struct Model {
    Grid grid;
    int advance=0,cut=0;
    Road left,right,vertical;
    Bend bend;
    Fork fork;
    std::pair<int,int> tile(Pt p) const {return grid.tile(bend.to(p));}
    void validate(int p) {
        need(p>0 && p<=maxSpeed);
        grid.init(p);
        if(bend.active()) {
            need(!fork.active());
            bend.validate();
            need((grid.u==Pt{2,0}) && (grid.v==Pt{0,1}));
            need(vertical.gaps.size()==2);
            auto lo=vertical.gaps[0],hi=vertical.gaps[1];
            need(lo.hi==0 && hi.lo==0 && lo.lo<0 && hi.hi>0);
            // Width is safe to compute after Road::validate.
        }
        need(advance>=halo && advance<=p && -maxAddress<=cut && cut<=maxAddress);
        need(I(regions::norm(grid.u))*advance<=p);
        // At the wrap, the output uses age n+1. A transverse
        // neighbor can itself have age n+1, hence n+2 in all.
        need(left.gaps.size()<=1);
        left.validate(grid.u,p,1);
        right.validate(grid.u,p,1);
        vertical.validate(grid.v,p,2);
        if(bend.active()) need(vertical.gaps[0].end()<=0 && vertical.gaps[1].cut>=1);
        if(fork.active()) fork.validate(grid,left,right,cut,advance,p);
        if(left.gaps.empty()) need(left.fixed==0);
        else need(left.gaps.back().hi==0 && left.gaps.back().end()<=cut-halo);
        if(right.gaps.empty()) need(right.fixed==advance);
        else need(right.gaps.front().lo==advance && cut+advance<=right.gaps.front().cut);
    }
    template<class Z> std::pair<Z,Z> project(Z i,Z j,Z n) const {
        Z x,age;
        if(i<cut-halo) {
            x=left.project(i,n);
            age=n;
        } else if(i<cut+advance*(n+1)) {
            Z m=floorDiv(i-cut,advance);
            x=i-m*advance;
            age=n-m;
        } else {
            return {right.project(i,n),j};
        }
        return {x,vertical.project(j,age)};
    }
    bool source(int i,int j,Source& s) const {
        if(i>=cut+advance) {
            s.young=true;
            return right.source(i,s.x);
        }
        if(!vertical.source(j,s.y)) return false;
        if(i<cut-halo) return left.source(i,s.x);
        if(i<cut) return false;
        s.middle=true;
        s.eps=i>=cut+advance-halo;
        return true;
    }
    template<class Z> std::optional<Pt> key(Z x,Z y,Z n) const {
        VecOf<Z> p=bend.to(VecOf<Z>{x,y});
        Z i=floorDiv(grid.orientation*regions::cross(p,wide<Z>(grid.v)),grid.d);
        Z j=floorDiv(grid.orientation*regions::cross(wide<Z>(grid.u),p),grid.d);
        Z yTile=j;
        if(fork.active() && !fork.flatten(i,yTile,n,advance)) return {};
        auto [ii,jj]=project(i,yTile,n);
        if(fork.active()) jj=fork.raised(ii,jj);
        VecOf<Z> q=bend.from(p+scaled(grid.u,ii-i)+scaled(grid.v,jj-j));
        if(q.x< -maxAddress || q.x>maxAddress || q.y< -maxAddress || q.y>maxAddress) return {};
        return Pt{int(q.x),int(q.y)};
    }
    // The checker only needs n=0 and n=1. Keep intermediate products wide.
    Pt projectSmall(Pt p,int i,int j,int n) const {
        I yTile=j;
        if(fork.active()) need(fork.flatten<I>(i,yTile,n,advance));
        auto [a,b]=project<I>(i,yTile,n);
        if(fork.active()) b=fork.raised(a,b);
        auto z=bend.to(p);
        auto [x,y]=bend.from(wide(z)+scaled(grid.u,a-i)+scaled(grid.v,b-j));
        need(-maxAddress<=x && x<=maxAddress && -maxAddress<=y && y<=maxAddress);
        return {int(x),int(y)};
    }
    template<class Z,class Emit> void terms(Pt k,const Source& s,Z n,Emit& emit) const {
        if(fork.active() && s.young) {
            auto [i,j]=grid.tile(k);
            if(fork.applies(i,j)) {
                // All head keys keep a constant flat transverse index.
                // Lift increases linearly on the whole emitted segment.
                Pt speed=scale(grid.u,s.x.speed)+scale(grid.v,fork.slope*(s.x.speed-advance));
                Pt step=scale(grid.u,s.x.step)+scale(grid.v,fork.slope*s.x.step);
                Z last=s.x.grows()?n+s.x.bonus:0;
                emit(TermOf<Z>{wide<Z>(k)+scaled(speed,n),step,{},last,last?1:0});
                return;
            }
        }
        if(!bend.active()) return flatTerms(k,s,n,emit);
        auto q=bend.to(k);
        auto output=[&](const TermOf<Z>& a){emit(bend.physical(a,q.y<0?-1:1));};
        flatTerms(q,s,n,output);
    }
    template<class Z,class Emit> void flatTerms(Pt k,const Source& s,Z n,Emit& emit) const {
        const auto u=grid.u,v=grid.v;
        Pt vy=scale(v,s.y.speed),dy=scale(v,s.y.step);
        if(s.middle) {
            Z h=n+s.eps;
            Pt a=scale(u,advance);
            VecOf<Z> origin=wide<Z>(k)-scaled(a,Z(s.eps))+scaled(vy,h);
            emit(TermOf<Z>{origin,a-vy,dy,h,s.y.grows()?2:1});
            for(int b=1;b<=s.y.bonus;++b)
                emit(TermOf<Z>{origin+scaled(dy,h+b),a-vy-dy,{},h,1});
            return;
        }
        Pt vx=scale(u,s.x.speed),dx=scale(u,s.x.step);
        VecOf<Z> origin=wide<Z>(k)+scaled(vx,n)+scaled(vy,s.young?0:n);
        Z xlast=s.x.grows()?n+s.x.bonus:0;
        Z ylast=s.y.grows()?(s.young?0:n)+s.y.bonus:0;
        if(!xlast) {emit(TermOf<Z>{origin,dy,{},ylast,ylast?1:0});return;}
        if(!ylast) {emit(TermOf<Z>{origin,dx,{},xlast,1});return;}
        // A rectangular Cartesian product is two triangles and a bounded
        // number of fringe rows. Its diagonals are disjoint by construction.
        if(s.young) {
            for(Z j=0;j<=ylast;++j)
                emit(TermOf<Z>{origin+scaled(dy,j),dx,{},xlast,1});
            return;
        }
        Z h=std::min(xlast,ylast);
        emit(TermOf<Z>{origin,dx,dy,h,2});
        emit(TermOf<Z>{origin+scaled(dx,h)+scaled(dy,h),Pt{}-dx,Pt{}-dy,h-1,2});
        for(Z i=h+1;i<=xlast;++i) emit(TermOf<Z>{origin+scaled(dx,i),dy,{},h,1});
        for(Z j=h+1;j<=ylast;++j) emit(TermOf<Z>{origin+scaled(dy,j),dx,{},h,1});
    }
};

// No table of future cells is supplied. Every normalized source is itself
// a cell of B(0). Verify all other live cells by retraction, then use the
// exact size of the disjoint union to exclude even unobserved extra cells.
template<class F> inline void scan(const Board& b,F&& fn) {
    for(auto [k,bits]:b) {
        int x=int(((k&(stride-1))-bias)*64),y=int(k>>32);
        for(;bits;bits&=bits-1) fn(Pt{x+std::countr_zero(bits),y});
    }
}
inline Polynomial learn(const Model& m,const Board& b) {
    Polynomial f;
    I size=0;
    scan(b,[&](Pt p){
        auto [i,j]=m.tile(p);
        Source s;
        if(m.fork.active()) {
            I v=j;
            need(m.fork.flatten<I>(i,v,0,m.advance));
        }
        if(m.source(i,j,s)) s.add(f);
        else need(at(b,m.projectSmall(p,i,j,0)));
        ++size;
    });
    need(f.base==size && f.second>0);
    return f;
}
inline void match(const Model& m,const Board& start,const Board& next,const Polynomial& f) {
    need(f.eval(1)==population(next));
    scan(next,[&](Pt p){
        auto [i,j]=m.tile(p);
        need(at(start,m.projectSmall(p,i,j,1)));
    });
}
} // namespace bands
