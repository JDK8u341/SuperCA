#pragma once
// SCE13 uses velocities relative to the source. Its first group is
// always the source, at rest in that frame. An emitted cell has age
// zero one period later, after removal of the source translation.
namespace linear {
inline bool applicable(const Data& d) {
    return d.period>0 && !d.program && !d.area && !d.band &&
           (!d.deposit.empty() || !d.trains.empty());
}

inline void write(std::ostream& out,const Data& d) {
    if(!applicable(d)) throw std::logic_error("expected a linear certificate");
    const Pt v=d.trains.empty() && d.stream.empty() ? d.drift : Pt{};
    const auto source=std::find_if(d.groups.begin(),d.groups.end(),
                                  [&](const Group& g){return g.delta==v;});
    if(source==d.groups.end()) throw std::logic_error("missing source group");
    out<<"SCE13 "<<d.stop<<" "<<d.period<<" "<<v.x<<" "<<v.y<<" "<<d.groups.size()
       <<" "<<(d.trains.empty()?1:d.trains.size())<<"\n";
    auto put=[&](Pt delta,const std::vector<Pt>& cells,Pt offset) {
        Pt u=delta-v;
        out<<u.x<<" "<<u.y<<" "<<cells.size()<<"\n";
        for(Pt q:cells) out<<q.x-offset.x<<" "<<q.y-offset.y<<"\n";
    };
    put(v,unpack(source->phase.front().words),{});
    for(auto i=d.groups.begin();i!=d.groups.end();++i)
        if(i!=source) put(i->delta,unpack(i->phase.front().words),{});
    if(d.trains.empty()) {
        if(d.stream.empty()) put({},d.deposit,v);
        else put(d.drift,d.stream.front(),{});
    } else {
        for(const auto& tr:d.trains) put(tr.delta,tr.phases.front(),{});
    }
}

// Only the checkpoint and period drive replay. No sizes, velocities
// or cells from the proposed partition are used to construct the index.
inline void compare(std::istream& in,const Data& d) {
    std::ostringstream text;
    write(text,d);
    std::istringstream expected(text.str());
    std::string field;
    expected>>field>>field>>field;
    while(expected>>field) {
        in>>std::ws;
        for(char c:field) recurrence::need(in.get()==c);
        auto next=in.peek();
        recurrence::need(next==std::char_traits<char>::eof() ||
                         std::isspace(static_cast<unsigned char>(next)));
    }
    in>>std::ws;
    recurrence::need(in.eof() && !in.bad());
}
} // namespace linear
