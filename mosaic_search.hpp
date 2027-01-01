// Infer a set of expanding components from projected gaps. This produces
// proposals only. Replay checks every side and all generations of a period.
#pragma once
struct Partition {
    Wall wall;
    I score=0;
};

inline std::vector<Partition> boundaries(const Board& b) {
    const auto pts=unpack(b);
    std::vector<Partition> candidates;
    std::vector<I> coords(pts.size());
    auto least=std::max<std::size_t>(16,pts.size()/50);
    for(int i=0;i<=3;++i) for(int j=-3;j<=3;++j) {
        if(!(i || j>0) || std::gcd(i,j)!=1) continue;
        Pt h{i,j};
        std::transform(pts.begin(),pts.end(),coords.begin(),[&](Pt q){return project(q,h);});
        std::sort(coords.begin(),coords.end());
        using Level=std::pair<I,I>;
        std::vector<Level> levels;
        for(std::size_t k=least;k+least<=coords.size();++k) {
            I gap=coords[k]-coords[k-1];
            if(gap<6*l1(h)) continue;
            I rank=gap*I(std::min(k,coords.size()-k))/l1(h);
            levels.push_back({rank,coords[k-1]+gap/2});
        }
        std::sort(levels.begin(),levels.end(),std::greater<>());
        // Each node consumes one seam. Additional gaps on the same
        // normal must remain reachable if the first choice fails.
        int count=0;
        for(auto [rank,level]:levels) {
            if(count++>=maxParts-1 || rank*10<levels[0].first) break;
            candidates.push_back({{h,level,0,0},rank});
        }
    }
    std::stable_sort(candidates.begin(),candidates.end(),[](auto& a,auto& b){return a.score>b.score;});
    if(candidates.size()>32) candidates.resize(32);
    return candidates;
}

inline Piece fitPart(const Board& first,const Board& x,const Board& y,int p,int t,std::size_t budget) {
    need(population(y)>population(x));
    Pt start=center(x);
    // An isolated transient can move a bounding box arbitrarily far.
    // Supplying the next frame as a second anchor removes that dependence.
    Board next=first;
    if(!first.empty()) {Stepper step;step.step(next);}
    for(auto& a:candidates(x,y,p)) {
        std::vector<Pt> anchors;
        auto add=[&](Pt q) {
            if(std::find(anchors.begin(),anchors.end(),q)==anchors.end())anchors.push_back(q);
        };
        if(!first.empty()) add(center(first)+scale(a.drift,t/p));
        if(!next.empty() && t>0) add(center(next)+scale(a.drift,(t-1)/p));
        add(start);
        for(Pt anchor:anchors) try {
            Chart c{anchor,a.u,a.v,a.drift};
            c.validate(p);
            need(inferCaps(c,x,y));
            Board f=x,g=y;
            Stepper sx,sy;
            for(int r=1;r<p;++r) {
                sx.step(f);sy.step(g);
                need(inferCaps(c,f,g));
            }
            auto leaf=certify(x,c,p,t,budget);
            leaf->phase.front().match(leaf->c,y,1);
            return std::move(static_cast<Piece&>(*leaf));
        } catch(const Reject&) {}
    }
    throw Reject{};
}

// A search budget limits backtracking. It cannot weaken any of the
// subsequent proof obligations. Failed subtrees retain no live leaves.
struct TreeSearch {
    int p,t;
    int probes=36;
    std::vector<Piece> parts;
    std::vector<Wall> walls;
    std::size_t left;

    TreeSearch(int period,int base,std::size_t budget) : p(period),t(base),left(budget) {}

    void rates(Wall& w,int lo,int mid,int hi) const {
        w.upperRate=INT64_MAX;
        w.lowerRate=INT64_MIN;
        for(int i=lo;i<mid;++i)
            w.upperRate=std::min(w.upperRate,-parts[i].topRate(Pt{}-w.h));
        for(int i=mid;i<hi;++i)
            w.lowerRate=std::max(w.lowerRate,parts[i].topRate(w.h));
        w.validate();
        for(int i=lo;i<mid;++i) confined(parts[i],above(w));
        for(int i=mid;i<hi;++i) confined(parts[i],below(w));
    }

    void fit(const Board& first,const Board& x,const Board& y,int room,bool root=false) {
        need(room>0 && probes>0 && population(y)>population(x));
        if(!root) try {
            auto piece=fitPart(first,x,y,p,t,left);
            left-=piece.storage();
            parts.push_back(std::move(piece));
            return;
        } catch(const Reject&) {}
        need(room>=2);
        int lo=int(parts.size()),node=int(walls.size());
        auto saved=left;
        // Try one seam at a time. A child may choose an unrelated normal.
        for(const auto& plan:boundaries(x)) {
            if(probes<=0) break;
            Wall w=plan.wall;
            Cut c{w.h,w.level,{}};
            try {
                auto [a,b]=split(x,c);
                auto [u,v]=split(y,c);
                need(population(u)>population(a) && population(v)>population(b));
                --probes;
                std::pair<Board,Board> initial;
                try {initial=split(first,c);} catch(const Reject&) {}
                walls.push_back(w);
                fit(initial.first,a,u,room-1);
                int mid=int(parts.size());
                fit(initial.second,b,v,room-(mid-lo));
                int hi=int(parts.size());
                walls[node].left=mid-lo;
                rates(walls[node],lo,mid,hi);
                return;
            } catch(const Reject&) {
                walls.resize(node);
                parts.resize(lo);
                left=saved;
            }
        }
        throw Reject{};
    }
};

inline std::shared_ptr<Program> mosaic(const Board& first,const Board& x,const Board& y,
                                        int p,int t,std::size_t budget) {
    if(population(x)<32 || population(x)>100000 || population(y)>180000) return {};
    try {
        TreeSearch tree(p,t,budget);
        tree.fit(first,x,y,maxParts,true);
        return assemble(std::move(tree.parts),std::move(tree.walls),t,p,budget);
    } catch(const Reject&) {return {};}
}
