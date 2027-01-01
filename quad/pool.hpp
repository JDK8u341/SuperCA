// Hash consing with full equality tests. A hash only selects the start
// of a probe sequence. Id 0 denotes an empty square at every height.
#pragma once
#include "bitplane.hpp"
#include <memory>

namespace superca::quad {
constexpr Id missing=UINT32_MAX;
constexpr Bits mix(Bits x) {
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
inline Bits code(Four q) {
    return mix(((Bits(q[1])<<32)|q[0])*0x9e3779b97f4a7c15ULL+((Bits(q[3])<<32)|q[2]));
}
inline Bits code(RowData s) {
    Bits a=0,b=0;
    std::size_t j=0;
    for(;j+1<s.size();j+=2) {
        a=(a^s[j])*0x9e3779b97f4a7c15ULL;
        b=(b^s[j+1])*0x94d049bb133111ebULL;
    }
    if(j<s.size()) a=(a^s[j])*0x9e3779b97f4a7c15ULL;
    return mix(a+std::rotl(b,29));
}

struct Budget {
    std::size_t limit,used=0;
    explicit Budget(std::size_t bytes):limit(bytes) {}
    void grow(std::size_t n) {
        if(n>limit-used)
            throw std::length_error("node storage limit reached, increase the memory budget");
        used+=n;
    }
};

// Fixed-size pages keep addresses stable across recursive insertions.
template<class T,unsigned shift> class Pages {
    static constexpr unsigned length=1u<<shift;
    std::vector<std::unique_ptr<T[]>> pages;
    Id count=0;
public:
    Id size() const {return count;}
    const T& operator[](Id id) const {return pages[id>>shift][id&(length-1)];}
    T& operator[](Id id) {return pages[id>>shift][id&(length-1)];}
    Id push(Budget& budget,T item) {
        if(count==missing) throw std::length_error("too many canonical nodes");
        if(!(count&(length-1))) {
            budget.grow(sizeof(T)*length);
            pages.emplace_back(std::make_unique_for_overwrite<T[]>(length));
        }
        (*this)[count]=item;
        return count++;
    }
};

struct Table {
    std::vector<Id> slots;
    void prepare(Budget& budget,Id n,auto&& hashOfId) {
        if(4*std::size_t(n)<3*slots.size()) return;
        std::size_t cap=std::max<std::size_t>(64,2*slots.size());
        budget.grow(cap*sizeof(Id));
        std::vector<Id> dest(cap);
        for(Id id=1;id<n;++id) {
            std::size_t i=hashOfId(id)&(cap-1);
            while(dest[i]) i=(i+1)&(cap-1);
            dest[i]=id;
        }
        slots.swap(dest);
        budget.used-=dest.size()*sizeof(Id);
    }
    Id& slot(Bits hash,auto&& equal) {
        std::size_t mask=slots.size()-1,i=hash&mask;
        while(slots[i] && !equal(slots[i])) i=(i+1)&mask;
        return slots[i];
    }
};

class Leaves {
    static constexpr Id page=256;
    std::vector<std::unique_ptr<Bits[]>> data;
    std::size_t words;
    Id count=0;
    Table t;
    Id push(Budget& budget,const Bits* start) {
        if(count==missing) throw std::length_error("too many canonical tiles");
        if(!(count%page)) {
            budget.grow(words*page*sizeof(Bits));
            data.emplace_back(std::make_unique_for_overwrite<Bits[]>(words*page));
        }
        Bits* p=data[count/page].get()+(count%page)*words;
        if(start) std::copy_n(start,words,p);
        else std::fill_n(p,words,0);
        return count++;
    }
public:
    Leaves(Budget& budget,std::size_t length):words(length) {push(budget,nullptr);}
    Id size() const {return count;}
    RowData operator[](Id id) const {
        return {data[id/page].get()+(id%page)*words,words};
    }
    Id intern(Budget& budget,RowData key) {
        if(std::all_of(key.begin(),key.end(),[](Bits x){return !x;})) return 0;
        t.prepare(budget,count,[&](Id i){return code((*this)[i]);});
        Id& slot=t.slot(code(key),[&](Id i){
            return std::equal(key.begin(),key.end(),(*this)[i].begin());
        });
        if(!slot) slot=push(budget,key.data());
        return slot;
    }
};

struct Branch {
    Four child;
    Id target=missing;
    Id other=missing;
};
class Layer {
    Table table;
    Pages<Branch,10> nodes;
public:
    Id size() const {return nodes.size();}
    Branch& operator[](Id id) {return nodes[id];}
    const Branch& operator[](Id id) const {return nodes[id];}
    void init(Budget& budget) {nodes.push(budget,Branch{{},0,0});}
    Id intern(Budget& budget,Four key) {
        if(key==Four{}) return 0;
        table.prepare(budget,size(),[&](Id i){return code(nodes[i].child);});
        Id& id=table.slot(code(key),[&](Id i){return nodes[i].child==key;});
        if(!id) id=nodes.push(budget,Branch{key});
        return id;
    }
};

class Pool {
    std::array<Layer,64> layers;
public:
    Kernel kernel;
    Budget budget;
    Leaves tiles;
    Pool(unsigned b,std::size_t bytes):kernel(b),budget(bytes),tiles(budget,kernel.words) {}
    Id count(unsigned d) const {return d ? layers.at(d).size() : tiles.size();}
    Branch& branch(unsigned d,Id key) {return layers[d][key];}
    Four child(unsigned d,Id key) const {return key ? layers[d][key].child : Four{};}
    Id join(unsigned d,Four key) {
        if(key==Four{}) return 0;
        auto& layer=layers[d];
        if(!layer.size()) layer.init(budget);
        return layer.intern(budget,key);
    }
    Id leaf(RowData key) {return tiles.intern(budget,key);}
};
} // namespace superca::quad
