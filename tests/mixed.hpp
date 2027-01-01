// Included by regions_test.cpp, using the same independent scalar rule,
// board equality, clipped rendering, and compressed-tile checks.
void guardTrap() {
    // Each clock is valid on its own. A stationary horizontal cut between
    // translated copies is clear through the whole observed prefix, but
    // their projected velocities do not certify its future.
    auto first=readPattern("saw195-64.txt");
    auto pts=unpack(first);
    for(auto& q:pts) q.y+=2304;
    auto second=pack(pts);
    auto a=contents("saw195.scg");
    auto b=replaceOnce(a," 1849 "," 4153 ");
    std::istringstream x(a),y(b);
    auto u=replay(first,x,4560),v=replay(second,y,4560);
    require(u.program() && v.program(),"translated clocks");
    auto p=first;
    Stepper sim;
    for(int i=0;i<=4560;++i) {
        require(!p.empty() && (p.back().k>>32)<2046 && (p.front().k>>32)+2304>=2048,
                "premature wall crossing");
        if(i<4560) sim.step(p);
    }
    reject(overlay(first,second),"SCU14 0 1 2048\n"+b+"AND\n"+a,4560);
}

void mixedCases(bool extended) {
    auto board=readPattern("examples/mixed.txt");
    const auto cert=contents("certificates/mixed.scu");
    const Big beyond=Big::time("18446744073709551616");
    const Big huge=Big::time("1"+std::string(100,'0'));
    const Big expected=Big::time("708921597751955150447603025313689196");
    auto w=compile(board,5000);
    require(w.composite() && w.certified() && w.covers(huge) && !w.period() &&
            w.checkpoint()==4560 && w.indexBytes()<=budget,"asynchronous discovery");
    require(exportCert(w)==cert,"SCU14 reproducibility");
    require(w[beyond].population()==expected && w[__uint128_t(1)<<64].population()==expected,
            "mixed machine overflow");
    std::istringstream in(cert);
    auto other=replay(board,in,4560,w.indexBytes());
    require(other.indexBytes()==w.indexBytes() && other.composite(),"replay budget accounting");
    require(other[huge].population()==w[huge].population(),"huge replay");
    auto b=board;
    Stepper sim;
    for(int t=0;t<=5000;++t) {
        auto frame=w[t];
        require(frame.population()==population(b) && other[t].population()==frame.population(),
                "mixed population at "+std::to_string(t));
        ++checked.populations;
        if(t<4 || t%331==0 || (t>=903 && t<=905) || (t>=4559 && t<=4561) || t==5000) {
            whole(frame,b,t);
            if(t==0 || t==903 || t==904 || t==4560 || t==5000) {
                inspect(w,t,&b);
                window(frame,0,290,320,300,&b);
            }
        }
        if(t<5000) {
            if(t==0 || t==903 || t==4559 || t==4999) {
                auto check=scalar(b);
                sim.step(b);
                require(b==check,"mixed scalar rule");
            } else sim.step(b);
        }
    }
    for(U t:{U(4560),U(556319),U(556320),U(556321),last-1,last}) {
        inspect(w,t,nullptr,t==last-1);
        std::ostringstream a,b;
        w[t].dump(a);
        w[Big(t)].dump(b);
        require(a.str()==b.str(),"SCU14 machine/Big export mismatch");
    }
    inspectBigFrame(w,beyond);
    inspectBigFrame(w,huge);
    // Supply a different valid wall. Verification is independent of the
    // heuristic ranking of the discovered wall.
    std::istringstream alt(replaceOnce(cert,"1 -1 -277","1 -2 -904"));
    require(replay(board,alt,4560)[beyond].population()==expected,"alternative wall");
    for(const char* bad:{"0 0 0","2049 -1 -277","1 -1 -1000000000001",
                         "1 -1 0","1 -1 -277 trailing","1 -1 -478"})
        reject(board,replaceOnce(cert,"1 -1 -277",bad));
    reject(board,replaceOnce(cert,"AND\n",""));
    reject(board,replaceOnce(cert,"AND\n","AND\nAND\n"));
    reject(board,replaceOnce(cert,"SCR2","SCU14"));
    reject(board,replaceOnce(cert," 285 15"," 285 16"));
    reject(board,replaceOnce(cert,"factor=121","factor=122"));
    reject(board,cert+"unused");
    reject(board,cert,4559);
    reject(board,cert,4560,w.indexBytes()-1);
    guardTrap();
    if(extended) {
        for(int i=0;i<8;++i) {
            Symmetry sym{i};
            auto changed=sym.apply(board,false);
            auto u=compile(changed,5000);
            require(u.composite() && u[huge].population()==w[huge].population(),"transformed hybrid");
            for(U t:{U(0),U(904),U(4560),U(556319),last}) {
                auto f=w[t],g=u[t];
                require(f.population()==g.population(),"transformed population");
                for(Pt p:std::array<Pt,4>{{{15,60},{19,592},{209,202},{128,352}}}) {
                    auto [x,y]=sym.map(p.x,p.y);
                    require(g.at(x,y)==f.at(p.x,p.y),"transformed cell");
                }
            }
            std::istringstream saved(exportCert(u));
            require(replay(changed,saved,5000)[beyond].population()==expected,"transformed replay");
            ++checked.mutants;
        }
    }
    std::cout<<"OK mixed, including invalid future projection"<<std::endl;
}
