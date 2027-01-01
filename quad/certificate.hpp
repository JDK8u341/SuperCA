// SCQ1 serializes a proof graph, not a sequence of trusted snapshots.
// Every referenced fact is about a smaller square. The checker obtains
// the initial and output boards independently of this file.
#pragma once
#include "orbit.hpp"
#include <deque>

namespace superca::quad {

class Writer {
    std::ostream& out;
    std::array<char,65536> data;
    std::size_t n=0;
public:
    std::size_t bytes=0;
    explicit Writer(std::ostream& output):out(output) {}
    void flush() {
        out.write(data.data(),std::streamsize(n));
        if(!out) throw std::runtime_error("error writing SCQ1");
        bytes+=n;
        n=0;
    }
    void word(Id a) {
        if(n==data.size()) flush();
        for(unsigned i=0;i<4;++i) data[n++]=char((a>>(8*i))&255);
    }
    void wide(Bits a) {word(Id(a));word(Id(a>>32));}
    void quad(Four a) {for(Id i:a) word(i);}
    void frame(Frame f) {word(f.d);word(f.id);wide(Bits(f.x));wide(Bits(f.y));}
};

class Recorder {
    struct Fact {
        Bits tag=0;
        Id src=0,dst=0;
        std::array<Id,13> smaller{};
    };
    struct Op {Id jump,dst;Four refs;};
    using Path=std::vector<Op>;
    struct Level {
        std::deque<Fact> facts;
        // A single target has a full step, a crop, and at most one
        // positive remainder per height. Odd leaves also have two centers.
        std::array<std::vector<Id>,4> memo;
    };
    Orbit& orbit;
    Jump& engine;
    Pool& pool;
    std::array<Level,64> table;
    Path before,loop,after;
    Frame last;
    unsigned height=0;

    Id record(unsigned d,Id src,Bits t,bool ceil) {
        height=std::max(height,d);
        bool up=ceil && d==1 && (engine.b&1);
        Bits tag=t|(Bits(up)<<63);
        unsigned role=!t ? 0 : t==engine.capacity(d) ? (up?2:1) : 3;
        auto& rows=table[d].facts;
        auto& cached=table[d].memo[role];
        if(src>=cached.size()) cached.resize(std::max<std::size_t>(pool.count(d),std::size_t(src)+1),missing);
        if(cached[src]!=missing) {
            if(rows[cached[src]].tag!=tag) throw std::logic_error("mixed remainder in SCQ1");
            return cached[src];
        }
        Fact f;
        f.tag=tag;
        f.src=src;
        if(src && t && d>1) {
            auto q=pool.child(d,src);
            Grid g=engine.split(d,q);
            Bits cap=engine.capacity(d-1),a=t>cap?cap:0;
            Id mid[9];
            const auto& prev=table[d-1].facts;
            for(unsigned y=0;y<3;++y) for(unsigned x=0;x<3;++x) {
                auto j=x+3*y;
                Id key=pool.join(d-1,g.box(x,y));
                f.smaller[j]=record(d-1,key,a,false);
                mid[j]=prev[f.smaller[j]].dst;
            }
            Four result;
            for(unsigned i=0;i<4;++i) {
                auto p=mid+(i%2)+3*(i/2);
                Id key=pool.join(d-1,{p[0],p[1],p[3],p[4]});
                f.smaller[9+i]=record(d-1,key,t-a,true);
                result[i]=prev[f.smaller[9+i]].dst;
            }
            f.dst=pool.join(d-1,result);
        } else f.dst=engine.inner(d,src,t,up);
        if(rows.size()>=missing) throw std::length_error("SCQ1 layer too large");
        cached[src]=Id(rows.size());
        rows.push_back(f);
        return cached[src];
    }
    void trims(Path& path,Frame f,Frame target) {
        height=std::max(height,f.d);
        while(f.d>target.d) {
            Four q=pool.child(f.d,f.id),out;
            for(unsigned i=0;i<4;++i) {
                auto a=pool.child(f.d-1,q[i]);
                out[i]=a[3-i];
                a[3-i]=0;
                if(a!=Four{}) throw std::logic_error("attempt to trim live matter");
            }
            Coord n=f.width(engine.b)/4;
            f={f.x+n,f.y+n,f.d-1,pool.join(f.d-1,out)};
            path.push_back({0,f.id,{}});
        }
        if(f!=target) throw std::logic_error("inconsistent SCQ1 route");
    }
    void edge(Path& path,Frame f,Bits t,Frame target) {
        Four refs,out;
        for(unsigned i=0;i<4;++i) {
            Four q{};
            q[3-i]=f.id;
            refs[i]=record(f.d+1,pool.join(f.d+1,q),t,false);
            out[i]=table[f.d+1].facts[refs[i]].dst;
        }
        auto margin=f.width(engine.b)/2;
        Frame g{f.x-margin,f.y-margin,f.d+1,pool.join(f.d+1,out)};
        path.push_back({1,g.id,refs});
        trims(path,g,target);
    }
    void span(Path& path,std::size_t from,std::size_t end) {
        for(auto j=from;j<end;++j) {
            auto a=orbit.history.at(j),b=orbit.history.at(j+1);
            edge(path,a.frame,Bits(b.time-a.time),b.frame);
        }
    }
public:
    Recorder(Orbit& o,const Answer& a):orbit(o),engine(o.engine),pool(engine.pool),last(a.frame) {
        trims(before,o.initial,o.history.at(0).frame);
        std::size_t anchor=a.skipped ? o.cycle.value() : a.base;
        span(before,0,anchor);
        if(a.skipped) {
            span(loop,anchor,o.history.size()-1);
            span(after,anchor,a.base);
        }
        if(a.remainder) edge(after,o.history.at(a.base).frame,a.remainder,a.frame);
        for(unsigned d=1;d<=height;++d)
            for(auto& r:table[d].memo) std::vector<Id>{}.swap(r);
    }
    std::size_t facts() const {
        std::size_t n=0;
        for(const auto& a:table) n+=a.facts.size();
        return n;
    }
    std::size_t write(std::ostream& out) const {
        Writer w(out);
        w.word(0x31514353); // SCQ1, little endian
        w.word(engine.b);w.word(engine.quantum);w.word(height);
        w.frame(orbit.initial);w.frame(last);
        for(auto p:{&before,&loop,&after}) {
            ensure(p->size()<=UINT32_MAX,"SCQ1 route too long");
            w.word(Id(p->size()));
        }
        w.word(pool.count(0)-1);
        for(unsigned d=1;d<=height;++d) {
            w.word(std::max<Id>(1,pool.count(d))-1);
            w.word(Id(table[d].facts.size()));
        }
        for(auto p:{&before,&loop,&after}) for(const auto& op:*p) {
            w.word(op.jump);w.word(op.dst);w.quad(op.refs);
        }
        for(Id i=1;i<pool.count(0);++i)
            for(Bits v:pool.tiles[i]) w.wide(v);
        for(unsigned d=1;d<=height;++d) {
            for(Id i=1;i<pool.count(d);++i) w.quad(pool.child(d,i));
            for(const auto& f:table[d].facts) {
                w.word(f.src);w.word(f.dst);w.wide(f.tag);
                if(d>1) for(Id i:f.smaller) w.word(i);
            }
        }
        w.flush();
        return w.bytes;
    }
};
} // namespace superca::quad
