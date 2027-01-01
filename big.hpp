// Included in life64.cpp, inside namespace life64. Signed decimal integers
// for large generation queries. Only the divisor is fixed-width: it is
// always a period, step, speed, or determinant in a finite certificate.
#pragma once
class Big;
inline std::string decimal(const Big& n);

class Big {
    static constexpr unsigned base=1000000000;
    std::vector<unsigned> digits; // least significant group first
    bool negative=false;

    void trim() {
        while(!digits.empty() && !digits.back()) digits.pop_back();
        if(digits.empty()) negative=false;
    }
    int compareMagnitude(const Big& y) const {
        if(digits.size()!=y.digits.size()) return digits.size()<y.digits.size()?-1:1;
        for(std::size_t i=digits.size();i--;)
            if(digits[i]!=y.digits[i]) return digits[i]<y.digits[i]?-1:1;
        return 0;
    }
    // Return |x| % |d|. Writing quotient into x itself is also safe.
    U divide(I d,Big* quotient) const {
        if(!d) throw std::domain_error("division by zero");
        U v=d<0?U(0)-U(d):U(d);
        U rem=0;
        if(quotient) {
            quotient->negative=negative!=(d<0);
            quotient->digits.resize(digits.size());
        }
        for(std::size_t i=digits.size();i--;) {
            __uint128_t chunk=__uint128_t(rem)*base+digits[i];
            if(quotient) quotient->digits[i]=unsigned(chunk/v);
            rem=U(chunk%v);
        }
        if(quotient) quotient->trim();
        return rem;
    }

    void magnitude(__uint128_t a) {
        while(a) {
            digits.push_back(unsigned(a%base));
            a/=base;
        }
    }

public:
    Big()=default;
    Big(Wide n) : negative(n<0) {
        magnitude(negative?__uint128_t(0)-__uint128_t(n):__uint128_t(n));
    }
    // Constrain this overload so smaller integer literals stay unambiguous.
    template<class T> requires std::is_same_v<T,__uint128_t>
    Big(T n) {magnitude(n);}
    static Big parse(std::string_view s,bool signedValue=true) {
        Big n;
        if(signedValue && !s.empty() && (s[0]=='-' || s[0]=='+')) {
            n.negative=s[0]=='-';
            s.remove_prefix(1);
        }
        if(s.empty() || s.find_first_not_of("0123456789")!=std::string_view::npos)
            throw std::invalid_argument(signedValue?"expected integer coordinate":"expected nonnegative time");
        while(!s.empty()) {
            auto count=std::min<std::size_t>(9,s.size());
            unsigned group=0;
            for(auto c:s.substr(s.size()-count)) group=group*10+unsigned(c-'0');
            n.digits.push_back(group);
            s.remove_suffix(count);
        }
        n.trim();
        return n;
    }
    static Big time(std::string_view s) {return parse(s,false);}
    friend std::string decimal(const Big& n) {
        if(n.digits.empty()) return "0";
        std::string result=n.negative?"-":"";
        result+=std::to_string(n.digits.back());
        for(std::size_t i=n.digits.size()-1;i--;) {
            auto part=std::to_string(n.digits[i]);
            result.append(9-part.size(),'0');
            result+=part;
        }
        return result;
    }
    friend std::ostream& operator<<(std::ostream& o,const Big& n) {return o<<decimal(n);}
    explicit operator bool() const {return !digits.empty();}
    // All narrowing is checked, including array offsets after phase reduction.
    template<class T> requires(std::is_integral_v<T> && sizeof(T)<=8)
    explicit operator T() const {
        if(digits.size()>3) throw std::overflow_error("integer does not fit");
        Wide n=0;
        for(std::size_t i=digits.size();i--;) n=n*base+digits[i];
        if(negative) n=-n;
        if(n<std::numeric_limits<T>::min() || n>std::numeric_limits<T>::max())
            throw std::overflow_error("integer does not fit");
        return T(n);
    }
    friend bool operator==(const Big&,const Big&)=default;
    friend std::strong_ordering operator<=>(const Big& x,const Big& y) {
        if(x.negative!=y.negative) return y.negative<=>x.negative;
        return (x.negative?-1:1)*x.compareMagnitude(y)<=>0;
    }
    Big operator-() const {
        Big value=*this;
        if(value) value.negative=!negative;
        return value;
    }
    Big& operator+=(const Big& y) {
        if(!y) return *this;
        if(negative==y.negative) {
            digits.resize(std::max(digits.size(),y.digits.size()));
            unsigned carry=0;
            for(std::size_t i=0;i<digits.size();++i) {
                unsigned v=digits[i]+carry+(i<y.digits.size()?y.digits[i]:0);
                carry=v>=base;
                digits[i]=v-carry*base;
            }
            if(carry) digits.push_back(carry);
        } else if(compareMagnitude(y)<0) {
            Big t=y;
            t+=*this;
            *this=std::move(t);
        } else {
            unsigned borrow=0;
            for(std::size_t i=0;i<digits.size();++i) {
                unsigned v=borrow+(i<y.digits.size()?y.digits[i]:0);
                borrow=digits[i]<v;
                digits[i]=digits[i]+borrow*base-v;
            }
            trim();
        }
        return *this;
    }
    Big& operator-=(const Big& y) {return *this+=-y;}
    Big& operator++() {return *this+=1;}
    friend Big operator+(Big a,const Big& b) {a+=b; return a;}
    friend Big operator-(Big a,const Big& b) {a-=b; return a;}
private:
    // Lower groups may end in zeros. Canonicalize both slices so zero
    // testing and the signed subtraction used by Karatsuba remain exact.
    Big part(std::size_t first,std::size_t end) const {
        Big out;
        out.digits.assign(digits.begin()+first,digits.begin()+end);
        out.trim();
        return out;
    }
    // Nonnegative, disjoint operands. Add y times base^offset in place.
    void addShifted(const Big& y,std::size_t offset) {
        if(!y) return;
        if(digits.size()<offset+y.digits.size()) digits.resize(offset+y.digits.size());
        unsigned carry=0;
        for(auto d:y.digits) {
            unsigned z=digits[offset]+d+carry;
            carry=z>=base;
            digits[offset++]=z-carry*base;
        }
        while(carry && offset<digits.size()) {
            unsigned z=digits[offset]+carry;
            carry=z>=base;
            digits[offset++]=z-carry*base;
        }
        if(carry) digits.push_back(carry);
    }
    static Big school(const Big& a,const Big& b) {
        Big result;
        result.digits.resize(a.digits.size()+b.digits.size());
        for(std::size_t i=0;i<a.digits.size();++i) {
            if(!a.digits[i]) continue;
            U carry=0;
            for(std::size_t j=0;j<b.digits.size();++j) {
                U v=U(a.digits[i])*b.digits[j]+result.digits[i+j]+carry;
                result.digits[i+j]=unsigned(v%base);
                carry=v/base;
            }
            result.digits[i+b.digits.size()]=unsigned(carry);
        }
        result.trim();
        return result;
    }
    // Multiplication by a period, coordinate, or small coefficient stays
    // linear in the length of the other operand. For large operands split
    // x=x0+B*x1 and y=y0+B*y1. Using a difference keeps each recursive
    // argument at most half as long, including all-nines inputs.
    static Big product(const Big& x,const Big& y) {
        if(x.digits.size()>y.digits.size()) return product(y,x);
        if(!x) return {};
        if(x.digits.size()<=48) return school(x,y);
        const auto m=(y.digits.size()+1)/2;
        auto y0=y.part(0,m),y1=y.part(m,y.digits.size());
        if(x.digits.size()<=m) {
            auto r=product(x,y0);
            r.addShifted(product(x,y1),m);
            return r;
        }
        auto x0=x.part(0,m),x1=x.part(m,x.digits.size());
        auto lo=product(x0,y0),hi=product(x1,y1);
        auto middle=(x1-x0)*(y0-y1);
        middle+=lo;
        middle+=hi;
        lo.addShifted(middle,m);
        lo.addShifted(hi,2*m);
        return lo;
    }
public:
    friend Big operator*(const Big& a,const Big& b) {
        auto result=product(a,b);
        result.negative=bool(result) && a.negative!=b.negative;
        return result;
    }
    Big& operator*=(const Big& b) {return *this=*this*b;}
    friend Big operator/(const Big& a,I d) {
        Big q;
        a.divide(d,&q);
        return q;
    }
    friend I operator%(const Big& a,I d) {
        I r=I(a.divide(d,nullptr));
        return a.negative?-r:r;
    }
};
