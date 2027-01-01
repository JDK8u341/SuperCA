// A cut and a translation, discovered from the exposed extremities of a
// pair of snapshots. These are parameters, not trusted motion labels.
// Included in namespace life64::regions.
#pragma once
struct Path {
    Pt low{},high{},axes{};
    int stride=0,lead=0;
    bool contact=false;
    bool selects(Pt p) const {
        return low.x<=p.x && p.x<=high.x && low.y<=p.y && p.y<=high.y;
    }
    void validate(const Chart& c,Pt v) const {
        need(inside(low,maxCoordinate) && inside(high,maxCoordinate) && selects(low));
        need(stride>0 && stride<=256 && lead>=0 && lead<=2048);
        need(inside(axes,2*maxPeriod*256));
        auto dx=scaled(v-c.drift,stride),dy=scaled(c.u,axes.x)+scaled(c.v,axes.y);
        need(dx.x==dy.x && dx.y==dy.y);
    }
};
struct Cut {
    Pt normal;
    I level;
    Pt delta;
    std::optional<Path> path={};
    bool selects(Pt p) const {return path?path->selects(p):I(normal.x)*p.x+I(normal.y)*p.y>=level;}
};
struct Layer {
    Cut cut;
    std::vector<Plane> plane;
};
inline I project(Pt p,Pt h) {return I(p.x)*h.x+I(p.y)*h.y;}
inline I greatest(const Board& b,Pt h) {
    I hi=INT64_MIN;
    for(auto p:unpack(b)) hi=std::max(hi,project(p,h));
    return hi;
}
inline std::pair<Board,Board> split(const Board& b,const Cut& c) {
    std::vector<Pt> above,below;
    for(Pt p:unpack(b))
        (c.selects(p)?above:below).push_back(p);
    need(!above.empty() && !below.empty());
    return {pack(above),pack(below)};
}

inline Layer verifyLayer(const Board& high,const Board& rest,const Cut& a,const Chart& c,
                         int p,std::size_t& bytes,std::size_t budget) {
    Pt h=a.normal;
    I speed=project(a.delta,h);
    // Every expanded point at n+1 has a predecessor in the same key
    // fibre at n, with one of these five changes of position.
    I required=project(c.drift,h)+std::max(std::abs(project(c.u,h)),std::abs(project(c.v,h)));
    need(speed>=required);
    Layer layer{a,{}};
    layer.plane.reserve(p);
    Board x=high,y=rest;
    Stepper sx,sy;
    for(int r=0;r<p;++r) {
        need(!x.empty() && !y.empty() && population(x)<=65536);
        need(-greatest(x,Pt{}-h)>greatest(y,h)+2*l1(h));
        layer.plane.emplace_back(x);
        bytes+=layer.plane.back().bytes();
        need(bytes<=budget);
        sx.step(x);sy.step(y);
    }
    need(x==recurrence::shift(high,a.delta));
    return layer;
}

inline std::optional<Cut> findCut(const Board& b,const Board& next,int p) {
    auto a=unpack(b),z=unpack(next);
    if(a.size()<16 || z.size()<=a.size()) return {};
    std::optional<Cut> result;
    I best=0;
    for(int u=-2;u<=2;++u) for(int v=-2;v<=2;++v) if(std::gcd(u,v)==1) {
        Pt h{u,v};
        auto greater=[&](Pt r,Pt s) {
            I x=project(r,h),y=project(s,h);
            return x!=y?x>y:std::tie(r.y,r.x)>std::tie(s.y,s.x);
        };
        auto far=*std::min_element(z.begin(),z.end(),greater);
        auto cap=std::min<std::size_t>(a.size()/2,512);
        std::partial_sort(a.begin(),a.begin()+cap+1,a.end(),greater);
        Pt vel=far-a.front();
        if(!inside(vel,p)) continue;
        for(std::size_t k=1;k<=cap;++k) {
            I lo=project(a[k-1],h),hi=project(a[k],h);
            I score=(lo-hi)*32/l1(h);
            if(lo-hi<=2*l1(h) || score<=best) continue;
            auto batch=pack(std::vector<Pt>(a.begin(),a.begin()+k));
            auto moved=recurrence::shift(batch,vel);
            if(!recurrence::contains(next,moved)) continue;
            if(recurrence::evolve(batch,p)!=moved) continue;
            best=score;
            result=Cut{h,lo,vel};
        }
    }
    return result;
}
