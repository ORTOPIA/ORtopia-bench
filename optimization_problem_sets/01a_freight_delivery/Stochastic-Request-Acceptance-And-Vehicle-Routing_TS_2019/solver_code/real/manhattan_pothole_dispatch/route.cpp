// Held-Karp labels, expanded by cardinality and kept only when a return is possible.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>
struct Label { int elapsed; int previous; };
using Key = std::uint64_t;
using Layer = std::unordered_map<Key,Label>;
Key key(unsigned mask,int last){return (Key(mask)<<5)|unsigned(last);}
int main(){
  int count;
  if(!(std::cin>>count))return 1;
  for(int job=0;job<count;++job){
    int n,budget;std::cin>>n>>budget;
    if(n>25 || n<0)return 2;
    std::vector<std::vector<int>> arc(n+2,std::vector<int>(n+2));
    for(auto& row:arc)for(int& t:row)std::cin>>t;
    const int anchor=n,depot=n+1;
    std::vector<Layer> layers(1);
    layers[0].emplace(key(0,anchor),Label{0,-1});
    int best_count=0,best_time=arc[anchor][depot];Key best_key=key(0,anchor);
    std::uint64_t labels=1;
    for(int length=0;length<n;++length){
      Layer next;
      for(const auto& item:layers.back()){
        unsigned mask=unsigned(item.first>>5);int last=int(item.first&31);
        unsigned avail=((1u<<n)-1)^mask;
        while(avail){
          int v=__builtin_ctz(avail);avail&=avail-1;
          int arrival=item.second.elapsed+arc[last][v];
          if(arrival+arc[v][depot]>budget)continue;
          Key k=key(mask|(1u<<v),v);
          auto result=next.emplace(k,Label{arrival,last});
          auto& label=result.first->second;
          if(!result.second && (arrival<label.elapsed || (arrival==label.elapsed && last<label.previous)))label={arrival,last};
        }
      }
      if(next.empty())break;
      best_count=length+1; best_time=std::numeric_limits<int>::max();
      for(const auto& item:next){
        int t=item.second.elapsed+arc[int(item.first&31)][depot];
        if(t<best_time || (t==best_time && item.first<best_key)){best_time=t;best_key=item.first;}
      }
      labels+=next.size();layers.push_back(std::move(next));
    }
    std::vector<int> order;
    for(int j=best_count;j>0;--j){
      unsigned mask=unsigned(best_key>>5);int v=int(best_key&31);
      order.push_back(v);int prior=layers[j].at(best_key).previous;
      best_key=key(mask^(1u<<v),prior);
    }
    std::reverse(order.begin(),order.end());
    std::cout<<best_count<<" "<<best_time<<" "<<labels;
    for(int v:order)std::cout<<" "<<v;
    std::cout<<"\n";
  }
}
