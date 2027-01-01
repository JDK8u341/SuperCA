// Independent base-ten oracle for the arbitrary-time arithmetic.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <vector>
namespace life64 {
using Wide=__int128_t;
using I=std::int64_t;
using U=std::uint64_t;
#include "../big.hpp"
}
using life64::Big;

static std::string oracle(std::string a,std::string b) {
    bool neg=(a[0]=='-')!=(b[0]=='-');
    if(a[0]=='-') a.erase(0,1);
    if(b[0]=='-') b.erase(0,1);
    std::vector<unsigned> columns(a.size()+b.size());
    for(std::size_t i=0;i<a.size();++i)
        for(std::size_t j=0;j<b.size();++j)
            columns[i+j+1]+=unsigned((a[i]-'0')*(b[j]-'0'));
    for(auto i=columns.size()-1;i>0;--i) {
        columns[i-1]+=columns[i]/10;
        columns[i]%=10;
    }
    std::string out;
    for(auto k:columns) if(k || !out.empty()) out+=char('0'+k);
    if(out.empty()) return "0";
    return neg?"-"+out:out;
}

int main() try {
    int tests=0;
    auto check=[&](const std::string& a,const std::string& b) {
        auto x=Big::parse(a),y=Big::parse(b);
        const auto expect=oracle(a,b);
        if(decimal(x*y)!=expect || decimal(y*x)!=expect) throw std::runtime_error("product mismatch");
        auto square=x;
        square*=square;
        if(decimal(square)!=oracle(a,a)) throw std::runtime_error("aliased product mismatch");
        ++tests;
    };
    std::mt19937_64 gen(4096);
    auto sample=[&](int n) {
        std::string out=gen()%2?"":"-";
        for(int i=0;i<n;++i) out+=char('0'+gen()%10);
        return out;
    };
    for(int n:{1,9,431,432,433,440,441,442,863,864,865,1728,1729,2600}) {
        check(std::string(n,'9'),"-"+std::string(2*n,'9'));
        check("1"+std::string(n,'0')+"1","-"+std::string(n,'0')+"7");
        check(sample(n),"-0");
        for(int m:{1,432,433,n/2+1,n,2*n+1}) check(sample(n),sample(m));
    }
    for(int i=0;i<256;++i) check(sample(400+gen()%1100),sample(400+gen()%2100));
    std::cout<<"PASS "<<tests<<" arbitrary-precision product and square pairs\n";
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n"; return 1;
}
