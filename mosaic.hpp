// An ordered binary tree of independently growing charts. The internal
// nodes are stored in preorder, with leaves stored separately in the same
// traversal. The old linear sequence is a tree with one left leaf per node.
#pragma once
constexpr int maxParts=12;

struct Wall {
    Pt h;
    I level,upperRate,lowerRate;
    int left=1; // number of leaves on the high side
    void validate() const {
        need(inside(h,2048) && h!=Pt{});
        need(-1000000000000LL<=level && level<=1000000000000LL);
        need(-1000000000<=lowerRate && lowerRate<=upperRate && upperRate<=1000000000);
    }
};

inline bool branched(const std::vector<Wall>& walls) {
    return std::any_of(walls.begin(),walls.end(),[](const Wall& w){return w.left!=1;});
}

// Leaf interval [lo,hi); exactly hi-lo-1 internal nodes precede the
// return. Never use a certificate-controlled index without validating it.
template<class V,class F> inline void walk(V& walls,F&& fn,int lo,int hi,int node) {
    if(hi-lo<=1) return;
    need(node>=0 && node<int(walls.size()));
    auto& w=walls[node];
    need(w.left>=1 && w.left<hi-lo);
    w.validate();
    int mid=lo+w.left;
    fn(w,lo,mid,hi);
    walk(walls,fn,lo,mid,node+1);
    walk(walls,fn,mid,hi,node+w.left);
}
template<class V,class F> inline void walk(V& walls,F&& fn) {
    need(walls.size()<maxParts);
    walk(walls,fn,0,int(walls.size()+1),0);
}

struct Guard {
    Pt normal;
    I bound,speed;
};
inline Guard above(const Wall& w) {return {Pt{}-w.h,-w.level,-w.upperRate};}
inline Guard below(const Wall& w) {return {w.h,w.level-1-2*l1(w.h),w.lowerRate};}

// A saturated key can grow only in the signed directions of the actual
// free axes. A direction absent from every key has no speed constraint.
inline I rate(const Chart& c,const Phase& f,Pt h) {
    I drift=project(c.drift,h),hi=drift;
    for(const auto& k:f.live) {
        auto [i,j]=c.tile(k.base);
        if(index(i)==c.hx) hi=std::max(hi,drift+sign(i)*project(c.u,h));
        if(index(j)==c.hy) hi=std::max(hi,drift+sign(j)*project(c.v,h));
    }
    return hi;
}

struct Piece {
    Chart c;
    std::vector<Phase> phase;
    std::size_t storage() const {
        std::size_t n=sizeof(Phase)*phase.capacity();
        for(auto& a:phase) n+=sizeof(Key)*a.live.capacity();
        return n;
    }
    void writeChart(std::ostream& out,int base) const {
        out<<"SCR2 "<<base<<" "<<phase.size();
        for(Pt a:{c.origin,c.u,c.v,c.drift}) out<<" "<<a.x<<" "<<a.y;
        out<<" "<<c.hx<<" "<<c.hy<<"\n";
        for(auto& a:phase) out<<decimal(a.count.base)<<" "<<decimal(a.count.first)<<" "
                              <<decimal(a.count.second)<<"\n";
    }
    I topRate(Pt h) const {
        I k=INT64_MIN;
        for(const auto& f:phase) k=std::max(k,rate(c,f,h));
        return k;
    }
};

#include "encounter.hpp"
struct Program : Piece {
    std::shared_ptr<const Encounter> meeting;
    int p=0;
    std::vector<Layer> layers;
    std::vector<Piece> more;
    std::vector<Wall> walls;
    template<class F> void parts(F&& fn) const {
        fn(static_cast<const Piece&>(*this));
        for(const auto& a:more) fn(a);
    }
    const char* status() const {
        if(meeting) return "certified_encounter";
        if(branched(walls)) return "certified_tree";
        if(!layers.empty() && layers.front().cut.path)
            return layers.front().cut.path->contact?"certified_contact":"certified_paths";
        return !more.empty()?"certified_mosaic":layers.empty()?"certified_quadratic":"certified_layers";
    }
    template<class Z> unsigned groups(unsigned r,const Z& turns) const {
        unsigned n=phase[r].extra;
        if(meeting) n+=meeting->count(r,turns);
        parts([&](const Piece& a){n+=unsigned(a.phase[r].live.size());});
        return n;
    }
    Polynomial polynomial(unsigned r) const {
        Polynomial f=phase[r].count;
        f.base+=phase[r].extra;
        for(auto& a:more) {
            auto& k=a.phase[r].count;
            f.base+=k.base;f.first+=k.first;f.second+=k.second;
        }
        return f;
    }
    template<class Z> Z count(unsigned r,const Z& n) const {
        Z total=polynomial(r).eval(n);
        if(meeting) total+=meeting->count(r,n);
        return total;
    }
    template<class Z> bool contains(unsigned r,Z x,Z y,Z n) const {
        if(meeting) {
            bool hit=false;
            meeting->visit(r,n,[&](const Plane& f,const VecOf<Z>& v){
                hit=hit || f.test(x-v.x,y-v.y);
            });
            if(hit) return true;
        }
        if(phase[r].at<Z>(c,x,y,n)) return true;
        for(auto& a:more) if(a.phase[r].at<Z>(a.c,x,y,n)) return true;
        for(auto& a:layers) {
            auto v=scaled(a.cut.delta,n);
            if(a.plane[r].test(x-v.x,y-v.y)) return true;
        }
        return false;
    }
    template<class Emit,class Z> void eachExtra(unsigned r,Z n,Emit&& emit) const {
        if(meeting) meeting->visit(r,n,[&](const Plane& f,const VecOf<Z>& v){
            for(Pt p:unpack(f.words)) emit(v.x+p.x,v.y+p.y);
        });
        for(auto& a:layers) {
            auto v=scaled(a.cut.delta,n);
            for(Pt p:unpack(a.plane[r].words))emit(v.x+p.x,v.y+p.y);
        }
    }
    template<class Emit,class Z> void eachTerm(unsigned r,Z n,Emit&& emit) const {
        parts([&](const Piece& a){
            for(const Key& k:a.phase[r].live)emit(expand<Z>(a.c,k,n));
        });
    }
    std::size_t bytes() const {
        std::size_t n=sizeof(Program)+storage();
        if(meeting) n+=meeting->bytes();
        n+=layers.capacity()*sizeof(Layer);
        for(const auto& layer:layers) for(auto& a:layer.plane) n+=a.bytes();
        n+=more.capacity()*sizeof(Piece)+walls.capacity()*sizeof(Wall);
        for(const auto& a:more) n+=a.storage();
        return n;
    }
    std::string describe(int t) const {
        std::ostringstream s;
        auto g=polynomial(0);
        s<<"quadratic base="<<t<<" period="<<p;
        if(!more.empty()) s<<" charts="<<(1+more.size());
        else s<<" origin=("<<c.origin.x<<","<<c.origin.y<<") u=("<<c.u.x<<","<<c.u.y
              <<") v=("<<c.v.x<<","<<c.v.y<<") drift=("<<c.drift.x<<","<<c.drift.y
              <<") caps="<<c.hx<<","<<c.hy<<" layers="<<layers.size();
        if(meeting) s<<" encounter_start="<<t+meeting->spec.skip*p
                     <<" outgoing_start="<<t+(meeting->spec.skip+meeting->spec.span)*p;
        s<<(meeting?" core_phase0=":" phase0=")<<decimal(g.base)<<"+"<<decimal(g.first)<<"*n+"<<decimal(g.second)<<"*binom(n,2)";
        return s.str();
    }
    void write(std::ostream& out,int base) const {
        if(meeting) meeting->spec.write(out);
        if(!more.empty()) {
            bool tree=branched(walls);
            out<<(tree?"SCT8 ":"SCM7 ")<<base<<" "<<p<<" "<<1+more.size()<<"\n";
            for(auto& w:walls) {
                if(tree) out<<w.left<<" ";
                out<<w.h.x<<" "<<w.h.y<<" "<<w.level<<" "<<w.upperRate<<" "<<w.lowerRate<<"\n";
            }
            parts([&](const Piece& a){a.writeChart(out,0);});
            return;
        }
        if(!layers.empty()) {
            bool paths=layers.front().cut.path.has_value();
            bool touch=paths && layers.front().cut.path->contact;
            out<<(touch?"SCJ10 ":paths?"SCP9 ":"SCL4 ")<<layers.size()<<"\n";
            for(auto& layer:layers) {
                auto [h,z,v,s]=layer.cut;
                need(paths==s.has_value() && (!paths || s->contact==touch));
                if(paths) out<<s->low.x<<" "<<s->low.y<<" "<<s->high.x<<" "<<s->high.y<<" "
                             <<v.x<<" "<<v.y<<" "<<s->stride<<" "<<s->axes.x<<" "<<s->axes.y
                             <<" "<<s->lead<<"\n";
                else out<<h.x<<" "<<h.y<<" "<<z<<" "<<v.x<<" "<<v.y<<"\n";
            }
        }
        writeChart(out,base);
    }
    template<class Z> void dump(std::ostream& out,Z n,unsigned r) const {
        out<<"LIFE64 2 "<<groups(r,n)<<" "<<decimal(count(r,n))<<"\n";
        eachExtra(r,n,[&](Z x,Z y){
            out<<"TILE 0 "<<decimal(x)<<" "<<decimal(y)<<" 0 0 0 0 0\n";
        });
        eachTerm(r,n,[&](const TermOf<Z>& a) {
            out<<"TILE "<<a.dim<<" "<<decimal(a.origin.x)<<" "<<decimal(a.origin.y)<<" "
               <<a.a.x<<" "<<a.a.y<<" "<<a.b.x<<" "<<a.b.y<<" "<<decimal(a.last)<<"\n";
        });
    }
};

inline std::vector<Board> partition(Board b,const std::vector<Wall>& walls) {
    std::vector<Board> parts(walls.size()+1);
    parts.front()=std::move(b);
    walk(walls,[&](const Wall& w,int lo,int mid,int) {
        auto [f,r]=split(parts[lo],{w.h,w.level,{}});
        parts[lo]=std::move(f);
        parts[mid]=std::move(r);
    });
    return parts;
}

// Each wall bounds the entire phase-zero fibre at every phase, and
// every possible one-cycle increase in that projection. Those bounds
// certify a Moore-radius gap for all future cycles, even at the wrap.
inline void confined(const Piece& a,Guard g) {
    need(a.topRate(g.normal)<=g.speed);
    for(const auto& f:a.phase) for(const Key& k:f.live) {
        Term t=expand(a.c,k,0);
        Wide top=t.origin.x*g.normal.x+t.origin.y*g.normal.y;
        if(t.dim) top+=t.last*std::max({I(0),project(t.a,g.normal),project(t.b,g.normal)});
        need(top<=g.bound);
    }
}

inline std::shared_ptr<Program> assemble(std::vector<Piece> parts,std::vector<Wall> walls,
                                         int t,int p,std::size_t budget) {
    need(2<=parts.size() && parts.size()<=maxParts && walls.size()+1==parts.size());
    walk(walls,[&](const Wall& w,int lo,int mid,int hi) {
        for(int j=lo;j<mid;++j) confined(parts[j],above(w));
        for(int j=mid;j<hi;++j) confined(parts[j],below(w));
    });
    auto result=std::make_shared<Program>();
    result->p=p;
    result->walls=std::move(walls);
    static_cast<Piece&>(*result)=std::move(parts[0]);
    result->more.reserve(parts.size()-1);
    for(std::size_t i=1;i<parts.size();++i) result->more.emplace_back(std::move(parts[i]));
    for(int r=0;r<p;++r)
        need(result->polynomial(r).fits((Wide(UINT64_MAX)-t-r)/p));
    need(result->bytes()<=budget);
    return result;
}
