// Initial extents describe the file or the random generator only. The
// simulator, certificate and queries always use the infinite integer plane.
// Included in namespace life64, after Board and number().
#pragma once

struct Size {
    int width=64, height=64;
    bool operator==(const Size&) const = default;
    void validate() const {
        if(width<1 || width>4096 || height<1 || height>4096)
            throw std::invalid_argument("initial width and height must each be in 1..4096");
    }
    std::string str() const {return std::to_string(width)+"x"+std::to_string(height);}
    Pt center() const {return {width/2,height/2};}
};

Size parseSize(const std::string& text) {
    auto sep=text.find_first_of("xX");
    auto side=[](const std::string& s) {
        if(s.empty()) throw std::invalid_argument("use N or WIDTHxHEIGHT for the initial size");
        return bounded(s.c_str(),4096,1);
    };
    int w=side(text.substr(0,sep));
    return {w,sep==std::string::npos?w:side(text.substr(sep+1))};
}

Board randomSoup(U seed,Size size) {
    size.validate();
    std::mt19937_64 rng(seed);
    Board b;
    // In row-major order each block consumes one independent word.
    // Bit 0 is on the left. A final short block cannot spill into the next row.
    for(int y=0;y<size.height;++y) for(int x=0;x<size.width;x+=64) {
        U word=rng();
        if(int n=size.width-x; n<64) word&=(U(1)<<n)-1;
        if(word) b.push_back({key({x,y}),word});
    }
    return b;
}
Board randomSoup(U seed,int width,int height) {return randomSoup(seed,Size{width,height});}
Board randomSoup(U seed) {return randomSoup(seed,Size{});}

struct Initial {
    Board cells;
    Size size;
    static Initial read(std::istream& in,std::optional<Size> expected={}) {
        if(expected) expected->validate();
        Size size{0,0};
        Board b;
        std::string row;
        while(in>>row) {
            if(row.size()>4096 || size.height>=4096)
                throw std::runtime_error("expected a rectangle up to 4096 by 4096");
            if(!size.width) size.width=int(row.size());
            if(int(row.size())!=size.width)
                throw std::runtime_error("inconsistent row width at row "+std::to_string(size.height+1));
            for(int x=0;x<size.width;x+=64) {
                U word=0;
                for(int j=0;j<64 && x+j<size.width;++j) {
                    char c=row[x+j];
                    if(c=='1' || c=='O') word|=U(1)<<j;
                    else if(c!='0' && c!='.') throw std::runtime_error("use 0/1 or ./O");
                }
                if(word) b.push_back({key({x,size.height}),word});
            }
            ++size.height;
        }
        if(!in.eof() || in.bad()) throw std::runtime_error("error reading the initial pattern");
        if(!size.height) throw std::runtime_error("empty input file");
        if(expected && size!=*expected)
            throw std::invalid_argument("expected initial size "+expected->str()+", got "+size.str());
        return {std::move(b),size};
    }
    static Initial file(const std::string& path,std::optional<Size> expected={}) {
        std::ifstream in(path);
        if(!in) throw std::runtime_error("cannot open "+path);
        return read(in,expected);
    }
    static Initial load(const std::string& input,std::optional<Size> expected={}) {
        if(input.starts_with("file:")) return file(input.substr(5),expected.value_or(Size{}));
        if(input.starts_with("pattern:")) return file(input.substr(8),expected);
        Size size=expected.value_or(Size{});
        return {randomSoup(number(input),size),size};
    }
    void write(std::ostream& out) const {
        size.validate();
        std::size_t i=0;
        for(int y=0;y<size.height;++y) {
            std::string row(size.width,'.');
            for(int x=0;x<size.width;x+=64) {
                if(i==cells.size() || cells[i].k!=key({x,y})) continue;
                for(U bits=cells[i++].bits;bits;bits&=bits-1) {
                    int col=x+std::countr_zero(bits);
                    if(col>=size.width) throw std::invalid_argument("point outside initial width");
                    row[col]='O';
                }
            }
            out<<row<<'\n';
        }
        if(i!=cells.size()) throw std::invalid_argument("board does not fit initial rectangle");
    }
};

Board readPattern(const std::string& path,bool soup=false) {
    return Initial::file(path,soup?std::optional(Size{}):std::nullopt).cells;
}
Board readSoup(const std::string& path) {return Initial::file(path,Size{}).cells;}
Board readSoup(const std::string& path,Size size) {return Initial::file(path,size).cells;}
Board readSoup(const std::string& path,int width,int height) {return readSoup(path,Size{width,height});}
