// Independent certificate: recursively price a relaxed continuation on demand,
// then traverse every exact elementary prefix whose bound is below the claim.
#include <algorithm>
#include <map>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using I=long long;constexpr I INF=1LL<<60,UNKNOWN=-(1LL<<61);
struct Arc {int j,dt,dq,memory;I reduced;};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 const I slack=stoll(argv[1]);const long cap=stol(argv[2]);long emitted=0;vector<int>path;
 int n,Q,svc,step,unit;if(!(cin>>n>>Q>>svc>>step>>unit)||n!=81||Q!=3100000||step!=300||unit!=50000)return 2;
 vector<int>q(n+1),lo(n+1),hi(n+1),uf(n+1);vector<I>pi(n+1);iota(uf.begin(),uf.end(),0);
 for(int i=0;i<=n;i++)cin>>q[i]>>lo[i]>>hi[i]>>pi[i];
 vector<vector<int>>t(n+1,vector<int>(n+1));vector<vector<I>>c(n+1,vector<I>(n+1));
 auto root=[&](int x){while(uf[x]!=x)x=uf[x];return x;};
 for(int i=0;i<=n;i++)for(int k=0;k<=n;k++){cin>>t[i][k]>>c[i][k];if(i&&k&&t[i][k]<step)uf[root(i)]=root(k);}
 int cutCount;
 if(!(cin>>cutCount)||cutCount<0||cutCount>128)return 11;
 struct Triple{int a,b,c;I weight;};
 vector<Triple> triples(cutCount);
 for(Triple& s:triples){
  if(!(cin>>s.a>>s.b>>s.c>>s.weight)||s.a<1||s.a>=s.b||s.b>=s.c||s.c>n||s.weight<0||s.weight>1000000000000LL)return 11;
 }
 I claim=0;vector<I>bounds(n+1);for(int i=1;i<=n;i++)cin>>bounds[i];vector<I> rebate(n+1);
 for(int i=1;i<=n;i++)cin>>rebate[i];
 if(!cin)return 3;
 using Mask=unsigned __int128;
 map<Mask,pair<I,vector<int>>> cheapest;
 vector<array<int,5>>near(n+1);vector<vector<int>>idx(n+1,vector<int>(n+1,-1));
 for(int i=1;i<=n;i++){
  vector<int>seq(n);iota(seq.begin(),seq.end(),1);
  auto rank=[&](int k){return make_tuple(root(k)!=root(i),t[i][k]+t[k][i],k);};
  sort(seq.begin(),seq.end(),[&](int a,int b){return rank(a)<rank(b);});
  for(int b=0;b<5;b++){near[i][b]=seq[b];idx[i][seq[b]]=b;}
  for(int k:seq)if(root(k)==root(i)&&idx[i][k]<0)return 4;
 }
 int H=*max_element(hi.begin()+1,hi.end())/step,load=Q/unit;vector<vector<int>>state(n+1,vector<int>(32,-1));int states=0;
 for(int i=1;i<=n;i++)for(int m=0;m<32;m++)if(m&(1<<idx[i][i]))state[i][m]=states++;
 vector<vector<Arc>>out(states);
 for(int i=1;i<=n;i++)for(int m=0;m<32;m++)if(state[i][m]>=0)for(int k=1;k<=n;k++){
  if(idx[i][k]>=0&&(m&(1<<idx[i][k])))continue;
  int memory=1<<idx[k][k];for(int b=0;b<5;b++)if((m&(1<<b))&&idx[k][near[i][b]]>=0)memory|=1<<idx[k][near[i][b]];
  out[state[i][m]].push_back({k,(t[i][k]+svc)/step,q[k]/unit,memory,c[i][k]-pi[k]});
 }
 vector<I>table((H+1)*(load+1)*states,UNKNOWN);long long cells=0;
 function<I(int,int,int,int)> lower=[&](int i,int m,int h,int w)->I{
  int s=state[i][m];I&v=table[(h*(load+1)+w)*states+s];
  if(v!=UNKNOWN)return v;
  cells++;I val=h+(t[i][0]+svc)/step<=hi[0]/step?c[i][0]:INF;
  for(auto&arc:out[s]){
   int g=max(lo[arc.j]/step,h+arc.dt),w2=w+arc.dq;if(g>hi[arc.j]/step||w2>load)continue;
   const I tail=lower(arc.j,arc.memory,g,w2);if(tail!=INF)val=min(val,arc.reduced+tail);
  }
  v=val;return v;
 };
 vector<bool>visited(n+1);long long prefixes=0,cut=0,full=0;
 function<bool(int,int,int,I)> check=[&](int i,int arrival,int total,I cost){
  if(arrival>hi[i]||total>Q)return true;
  visited[i]=true;path.push_back(i);prefixes++;int mask=0;for(int b=0;b<5;b++)if(visited[near[i][b]])mask|=1<<b;
  int remainingBins=(Q-total)/unit;
  I relaxed=lower(i,mask,arrival/step,load-remainingBins);
  I paid=0;
  for(const Triple& s:triples){
   const int hits=int(visited[s.a])+int(visited[s.b])+int(visited[s.c]);
   if(hits>=2)paid+=s.weight;
  }
  if(relaxed==INF||cost+paid+relaxed>=claim){cut++;visited[i]=false;path.pop_back();return true;}
  if(arrival+svc+t[i][0]<=hi[0]){full++;if(cost+paid+c[i][0]<claim){
        Mask key=0;I energy=c[i][0]+rebate[i];int previous=0;
        for(int customer:path){
           key|=Mask(1)<<(customer-1);
           energy+=c[previous][customer];
           previous=customer;
        }
        auto entry=cheapest.find(key);
        if(entry==cheapest.end() || energy<entry->second.first)cheapest[key]={energy,path};
        if(cheapest.size()>=size_t(cap))return false;
    }}
  for(int k=n;k>=1;k--)if(!visited[k]&&!check(k,max(lo[k],arrival+svc+t[i][k]),total+q[k],cost+c[i][k]-pi[k]))return false;
  visited[i]=false;path.pop_back();return true;
 };
 for(int k=n;k>=1;k--){claim=bounds[k]+slack+1;if(!check(k,max(lo[k],t[0][k]),q[k],c[0][k]-pi[k])){cerr<<"feasible counterexample"<<endl;return 10;}}
 for(const auto& [key,entry]:cheapest){
   cout<<entry.second.size();for(int v:entry.second)cout<<' '<<v;cout<<'\n';
 }
 cerr<<0<<" "<<prefixes<<" "<<cut<<" "<<full<<" "<<cells<<"\n";
}
