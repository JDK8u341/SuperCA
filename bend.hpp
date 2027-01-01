// Included inside life64::bands. Open a pair of oblique growth fronts
// about an inferred line. The map and its inverse preserve lattice cells.
#pragma once
struct Bend {
    Pt axis{};
    int seam=0;
    bool active() const {return axis!=Pt{};}
    Pt normal() const {return {-axis.y,axis.x};}
    void validate() const {
        need(regions::l1(axis)==1 && -10500000<=seam && seam<=10500000);
    }
    Pt to(Pt p) const {
        if(!active()) return p;
        int y=int(regions::project(p,normal()))-seam;
        return {int(regions::project(p,axis))-std::abs(y),y};
    }
    Vec to(Vec p) const {
        if(!active()) return p;
        Pt v=normal();
        Wide y=p.x*v.x+p.y*v.y-seam;
        return {p.x*axis.x+p.y*axis.y-(y<0?-y:y),y};
    }
    Vec from(Vec p) const {
        if(!active()) return p;
        return scaled(axis,p.x+(p.y<0?-p.y:p.y))+scaled(normal(),p.y+seam);
    }
    Board to(const Board& b) const {
        auto pts=unpack(b);
        for(Pt& q:pts) q=to(q);
        return pack(pts);
    }
    // The sign of the transverse index is invariant on each fibre.
    // Its inverse therefore acts by a single affine map on this term.
    Term physical(Term a,int sign) const {
        auto vec=[&](Pt d){return scale(axis,d.x+sign*d.y)+scale(normal(),d.y);};
        a.origin=from(a.origin);
        a.a=vec(a.a);a.b=vec(a.b);
        return a;
    }
};
