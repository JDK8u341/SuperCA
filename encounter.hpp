// Included in life64::regions. A moving pair can interact once, leaving
// a single translated pattern (possibly empty). All times below are in
// cycles of the background chart, measured from its checkpoint.
#pragma once
struct Traveller {
    Pt low{},high{},delta{};
    Cut cut() const {
        need(inside(low,maxCoordinate) && inside(high,maxCoordinate));
        need(low.x<=high.x && low.y<=high.y);
        return {{},0,delta,Path{low,high}};
    }
};

struct Meeting {
    int skip=0,span=0;
    Pt away{},between{},outgoing{};
    std::array<Traveller,2> pair{};
    void validate(int p) const {
        need(p>0 && p<=maxPeriod);
        need(skip>=0 && skip<=10000000/p && span>0 && span<=16384/p);
        need(inside(away,2048) && away!=Pt{} && inside(between,2048) && between!=Pt{});
        need(inside(outgoing,p));
        for(const auto& f:pair) {f.cut();need(inside(f.delta,p));}
    }
    void write(std::ostream& out) const {
        out<<"SCX11 "<<skip<<" "<<span;
        for(Pt q:{away,between,outgoing}) out<<" "<<q.x<<" "<<q.y;
        out<<"\n";
        for(const auto& f:pair)
            out<<f.low.x<<" "<<f.low.y<<" "<<f.high.x<<" "<<f.high.y<<" "
               <<f.delta.x<<" "<<f.delta.y<<"\n";
    }
    static Meeting read(std::istream& in) {
        Meeting m;
        need(bool(in>>m.skip>>m.span>>m.away.x>>m.away.y>>m.between.x>>m.between.y
                    >>m.outgoing.x>>m.outgoing.y));
        for(auto& f:m.pair)
            need(bool(in>>f.low.x>>f.low.y>>f.high.x>>f.high.y>>f.delta.x>>f.delta.y));
        return m;
    }
};

struct Encounter {
    Meeting spec;
    std::array<std::vector<Plane>,2> before;
    std::vector<Plane> joint;  // span complete cycles and one outbound cycle
    std::size_t bytes() const {
        std::size_t total=sizeof(Encounter);
        auto account=[&](const std::vector<Plane>& planes) {
            total+=(planes.capacity()-planes.size())*sizeof(Plane);
            for(const auto& f:planes) total+=f.bytes();
        };
        account(before[0]);account(before[1]);account(joint);
        return total;
    }
    template<class Z> std::size_t cycle(const Z& n) const {
        return n>=spec.skip+spec.span ? std::size_t(spec.span) : std::size_t(n-spec.skip);
    }
    template<class Z> unsigned count(unsigned r,const Z& n) const {
        if(n<spec.skip) return unsigned(before[0][r].count+before[1][r].count);
        return unsigned(joint[cycle(n)*before[0].size()+r].count);
    }
    template<class Z,class F> void visit(unsigned r,const Z& n,F&& fn) const {
        if(n<spec.skip) {
            for(int i=0;i<2;++i) fn(before[i][r],scaled(spec.pair[i].delta,n));
        } else {
            auto j=cycle(n);
            auto d=scaled(spec.outgoing,j==std::size_t(spec.span) ? n-spec.skip-spec.span : Z(0));
            fn(joint[j*before[0].size()+r],d);
        }
    }
};
