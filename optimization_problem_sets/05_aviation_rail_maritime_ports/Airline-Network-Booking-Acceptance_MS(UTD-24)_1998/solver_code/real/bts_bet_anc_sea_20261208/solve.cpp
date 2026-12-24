// Exact lower rounding of the unrestricted two-leg Bellman operator on a microcent grid.
// Output includes every value layer for operational lookup and independent certification.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using I64 = std::int64_t;
using I128 = __int128_t;

struct Law {
    I64 rate{}, weight{}, size{}, multiplier{};
    std::vector<I64> price, mass, tail_mass, tail_receipts;
    I128 gain(I64 threshold, I64 scale) const {
        if (threshold < 0) throw std::runtime_error("nonmonotone inventory values");
        I64 center = (threshold+scale/2)/scale;
        auto above = std::upper_bound(price.begin(),price.end(),center)-price.begin();
        I128 total=2*I128(scale)*(I128(scale)*tail_receipts[above]-I128(threshold)*tail_mass[above]);
        if (above>0 && price[above-1]==center) {
            I64 width=center*scale+scale/2-threshold;
            total+=I128(mass[above-1])*width*width;
        }
        return total*multiplier;
    }
};

int main(int argc,char** argv) {
    static_assert(std::endian::native==std::endian::little);
    if (argc!=3) throw std::runtime_error("usage: solve numeric-input.txt values.i64le");
    std::ifstream in(argv[1]);
    int c1,c2,K;
    I64 scale,lcm;
    in>>c1>>c2>>K>>scale>>lcm;
    if (!in || c1<=0 || c2<=0 || K<=0 || scale<=0 || scale%2 || lcm<=0)
        throw std::runtime_error("invalid dimensions");
    std::vector<Law> laws(3);
    for (auto& law:laws) {
        in>>law.rate>>law.weight>>law.size;
        if (!in || law.size<=0 || law.weight<=0 || lcm%law.weight) throw std::runtime_error("invalid law");
        law.multiplier=law.rate*(lcm/law.weight);
        for (int j=0;j<law.size;j++) {
            I64 f,n;in>>f>>n;
            if (!in || f<=0 || n<=0 || (j>0 && f<=law.price.back())) throw std::runtime_error("bad fare/weight");
            law.price.push_back(f);law.mass.push_back(n);
        }
        law.tail_mass.resize(law.size+1);
        law.tail_receipts.resize(law.size+1);
        for (I64 k=law.size;k-->0;) {
            law.tail_mass[k]=law.tail_mass[k+1]+law.mass[k];
            law.tail_receipts[k]=law.tail_receipts[k+1]+law.mass[k]*law.price[k];
        }
        if (law.tail_mass[0]!=law.weight) throw std::runtime_error("incomplete histogram");
    }
    const I128 divisor=2*I128(scale)*K*lcm;
    const int width=c2+1;
    std::vector<I64> prev((c1+1)*width,0), next(prev.size());
    std::ofstream out(argv[2],std::ios::binary|std::ios::trunc);
    auto write_layer=[&](const auto& v){
        out.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(I64));
        if(!out) throw std::runtime_error("incomplete value table");
    };
    write_layer(prev);
    for(int t=1;t<=K;++t){
        for(int i=0;i<=c1;++i)for(int j=0;j<=c2;++j){
            int x=i*width+j;
            auto future=prev[x];
            I128 gain=0;
            if(i) gain+=laws[0].gain(future-prev[x-width],scale);
            if(j) gain+=laws[1].gain(future-prev[x-1],scale);
            if(i && j) gain+=laws[2].gain(future-prev[x-width-1],scale);
            I128 value=I128(future)+gain/divisor;
            if(gain<0 || value>std::numeric_limits<I64>::max()) throw std::runtime_error("invalid value");
            next[x]=static_cast<I64>(value);
        }
        write_layer(next);prev.swap(next);
    }
    out.close();if (!out) throw std::runtime_error("close failed");
    std::cout<<prev.back()<<"\n";
}
