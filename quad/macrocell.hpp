// Read a finite, two-state Golly M2 DAG. The input is an initial frame.
// Comments are opaque. Cell addresses use the Golly convention, including
// the y offset of one at the upper left of the southeast root child.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace superca::quad {
using Id=std::uint32_t;
using Coord=std::int64_t;
using Bits=std::uint64_t;
using Count=__uint128_t;
using Four=std::array<Id,4>;

inline std::string number(Count n) {
    std::string s;
    do {s+=char('0'+n%10);n/=10;} while(n);
    std::reverse(s.begin(),s.end());
    return s;
}
inline void ensure(bool b,const std::string& message) {
    if(!b) throw std::runtime_error(message);
}
struct Rect {
    Coord left=0,top=0,right=0,bottom=0; // half open
    Coord width() const {return right-left;}
    Coord height() const {return bottom-top;}
    bool empty() const {return left==right || top==bottom;}
    Rect moved(Coord dx,Coord dy) const {
        return {left+dx,top+dy,right+dx,bottom+dy};
    }
    void add(Rect b) {
        if(b.empty()) return;
        if(empty()) {*this=b;return;}
        left=std::min(left,b.left);top=std::min(top,b.top);
        right=std::max(right,b.right);bottom=std::max(bottom,b.bottom);
    }
};
struct CellNode {
    Four child{};
    Bits bits=0;
    unsigned log=0;
};
struct Cells {
    std::vector<CellNode> nodes{{}};
    std::string generation="0";
    Id root() const {return Id(nodes.size()-1);}
    unsigned level() const {return nodes.back().log;}
    Coord originX() const {return -(Coord(1)<<(level()-1));}
    Coord originY() const {return originX()+1;}
    static bool white(char c) {return c==' ' || c=='\t';}
    static void skip(std::string_view& s) {
        while(!s.empty() && white(s.front())) s.remove_prefix(1);
    }
    static void append(CellNode& a,std::string_view line,const std::vector<CellNode>& old) {
        skip(line);
        auto get=[&]() {
            skip(line);
            Id n=0;
            auto [next,ec]=std::from_chars(line.data(),line.data()+line.size(),n);
            bool valid=ec==std::errc{} && (next==line.data()+line.size() || white(*next));
            if(!valid) throw std::runtime_error("expected nonnegative decimal index");
            line.remove_prefix(std::size_t(next-line.data()));
            return n;
        };
        if(!line.empty() && line.front()>='0' && line.front()<='9') {
            a.log=get();
            if(a.log<4 || a.log>62) throw std::runtime_error("M2 level must be in [4,62]");
            for(Id& c:a.child) {
                c=get();
                if(c>=old.size() || (c && old[c].log+1!=a.log))
                    throw std::runtime_error("invalid child index or height");
            }
            skip(line);
            if(!line.empty()) throw std::runtime_error("extra child data");
        } else {
            a.log=3;
            int x=0,y=0;
            while(!line.empty() && white(line.back())) line.remove_suffix(1);
            for(char c:line) {
                if(c=='$') {
                    if(++y>8) throw std::runtime_error("too many M2 rows");
                    x=0;
                } else {
                    if(y>=8 || x>=8 || (c!='*' && c!='.'))
                        throw std::runtime_error("invalid 8x8 leaf");
                    if(c=='*') a.bits|=Bits(1)<<(8*y+x);
                    ++x;
                }
            }
        }
    }
    static Cells read(std::istream& in) {
        Cells s;
        std::string row;
        if(!std::getline(in,row) || !row.starts_with("[M2]") ||
           (row.size()>4 && !white(row[4]) && row[4]!='\r'))
            throw std::runtime_error("expected an [M2] macrocell file");
        std::size_t line=1;
        while(std::getline(in,row)) {
            ++line;
            if(!row.empty() && row.back()=='\r') row.pop_back();
            if(row.empty()) continue;
            try {
                if(row.front()=='#') {
                    std::string_view field(row);
                    field.remove_prefix(std::min<std::size_t>(2,field.size()));
                    skip(field);
                    while(!field.empty() && white(field.back())) field.remove_suffix(1);
                    if(row.starts_with("#R") && field!="B3/S23" && field!="Life" && field!="23/3")
                        throw std::runtime_error("only unbounded B3/S23 is supported");
                    if(row.starts_with("#G")) {
                        if(field.empty() || field.find_first_not_of("0123456789")!=field.npos)
                            throw std::runtime_error("invalid generation");
                        s.generation=field;
                    }
                    continue;
                }
                if(s.nodes.size()>=UINT32_MAX) throw std::length_error("too many nodes");
                CellNode a;
                append(a,row,s.nodes);
                s.nodes.push_back(a);
            } catch(const std::runtime_error& e) {
                throw std::runtime_error("M2 line "+std::to_string(line)+": "+e.what());
            }
        }
        ensure(!in.bad() && s.root(),"missing M2 root or read error");
        return s;
    }
    static Cells open(const std::string& path) {
        std::ifstream stream(path);
        ensure(bool(stream),"cannot open "+path);
        return read(stream);
    }
    struct Summary {Rect box;Count population=0,leaves=0;};
    Summary stats() const {
        std::vector<Summary> info(nodes.size());
        for(std::size_t id=1;id<nodes.size();++id) {
            const auto& a=nodes[id];
            auto& b=info[id];
            if(a.log==3) {
                b.population=std::popcount(a.bits);
                b.leaves=bool(a.bits);
                for(Bits m=a.bits;m;m&=m-1) {
                    int j=std::countr_zero(m),x=j%8,y=j/8;
                    b.box.add({x,y,x+1,y+1});
                }
            } else {
                const Coord h=Coord(1)<<(a.log-1);
                for(int j=0;j<4;++j) {
                    auto q=info[a.child[j]];
                    b.population+=q.population;
                    b.leaves+=q.leaves;
                    b.box.add(q.box.moved((j%2)*h,(j/2)*h));
                }
            }
        }
        auto r=info.back();
        if(!r.box.empty()) r.box=r.box.moved(originX(),originY());
        return r;
    }
    bool at(Coord x,Coord y) const {
        Id id=root();
        Coord ox=originX(),oy=originY(),size=Coord(1)<<level();
        if(x<ox || y<oy || x>=ox+size || y>=oy+size) return false;
        Bits a=Bits(x-ox),b=Bits(y-oy);
        for(unsigned l=level();id && l>3;--l)
            id=nodes[id].child[((a>>(l-1))&1)+2*((b>>(l-1))&1)];
        return id && ((nodes[id].bits>>((a&7)+8*(b&7)))&1);
    }
    template<class F> void blocks(Id id,Coord x,Coord y,F& f) const {
        if(!id) return;
        const auto& a=nodes[id];
        if(a.log==3) {
            if(a.bits) f(x,y,a.bits);
            return;
        }
        Coord h=Coord(1)<<(a.log-1);
        for(int j=0;j<4;++j) if(a.child[j])
            blocks(a.child[j],x+(j%2)*h,y+(j/2)*h,f);
    }
    template<class F> void blocks(F&& f) const {blocks(root(),originX(),originY(),f);}
};
} // namespace superca::quad
