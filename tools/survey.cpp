// Regenerate the exact initial rows for independent verification of a
// combined benchmark CSV. Split by row index for parallel Lean workers.
#define LIFE64_NO_MAIN
#include "../life64.cpp"

int main(int argc,char** argv) try {
    using namespace life64;
    if(argc!=4) throw std::invalid_argument("usage: survey combined.csv path-prefix shards");
    std::ifstream in(argv[1]);
    if(!in) throw std::runtime_error("cannot read survey");
    int count=bounded(argv[3],128,1);
    std::vector<std::ofstream> out;
    for(int i=0;i<count;++i) {
        out.emplace_back(std::string(argv[2])+std::to_string(i)+".txt");
        if(!out.back()) throw std::runtime_error("cannot open shard");
    }
    std::string row;
    if(!std::getline(in,row) || !row.starts_with("size,seed,status,checkpoint,"))
        throw std::runtime_error("wrong CSV header");
    int n=0,other=0;
    while(std::getline(in,row)) {
        std::replace(row.begin(),row.end(),',',' ');
        std::istringstream fields(row);
        std::string size,status,pop,excess;
        U seed,bytes;
        int start,period,deposit,center,checks;
        if(!(fields>>size>>seed>>status>>start>>period>>deposit>>bytes>>pop>>center>>checks)
                || fields>>excess || status!="certified" || !period)
            throw std::runtime_error("invalid or uncovered row: "+row);
        if(deposit) {
            std::cout<<"separate growth check "<<size<<" seed "<<seed<<"\n";
            ++other;
            continue;
        }
        const auto d=parseSize(size);
        std::ostringstream photo;
        Initial{randomSoup(seed,d),d}.write(photo);
        std::string s=photo.str();
        std::replace(s.begin(),s.end(),'\n',' ');
        auto& file=out[n%count];
        file<<d.width<<" "<<d.height<<" "<<seed<<" "<<start<<" "<<period<<" "
            <<pop<<" "<<center<<" "<<s<<"\n";
        ++n;
    }
    if(!in.eof()) throw std::runtime_error("survey read error");
    for(auto& file:out) {
        file.close();
        if(!file) throw std::runtime_error("shard write error");
    }
    std::cout<<n<<" bounded samples, "<<other<<" growth samples\n";
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
