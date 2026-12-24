#include<bits/stdc++.h>
using namespace std;
int n,m,K,F,A,B,T,E,Q,DV,DS,PS;
int W[30][30],R[30],D[30],taild[30],who,cap,t0,limit,source,direct;
struct Val{int cost=INT_MAX;long long code;};
map<int,Val> best;
long long count0;
int time0(int d){return (9*d+49)/50;}
void dfs(int mask,int last,int start,int elapsed,int latest,int dist,int len,long long code){
 if(len){
  int travel=dist+taild[last];
  if(start+elapsed+T+time0(taild[last])<=limit){
   int cost=who==m?travel*DV+F:(travel+source-direct)*A+B*len;
   auto &q=best[mask];count0++;
   if(q.cost>cost)q={cost,code};
  }
 }
 if(len==cap)return;
 for(int i=1;i<=n;i++)if(!(mask>>(i-1)&1)){
  int s=max(start,R[i]),t=elapsed+(last?T:0)+time0(W[last][i]);
  int l=min(latest,D[i]-t);
  if(s>l)continue;
  dfs(mask|(1<<(i-1)),i,s,t,l,dist+W[last][i],len+1,32*code+i);
 }
}
int main(){
 cin>>n>>m>>K>>DS>>PS>>F>>DV>>A>>B>>T>>E>>Q;assert(n<=28);
 for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)cin>>W[i][j];
 for(int i=1;i<=n;i++)cin>>R[i]>>D[i];
 for(who=0;who<=m;who++){
  best.clear();count0=0;
  if(who==m){cap=DS;limit=Q;t0=0;source=direct=0;for(int i=0;i<=n;i++)taild[i]=W[i][0];}
  else{
   cap=PS;cin>>t0>>limit>>source>>direct;limit+=E;t0+=time0(source);
   for(int i=0;i<=n;i++)cin>>taild[i];
  }
  dfs(0,0,t0,0,200000,0,0,0);
  cout<<who<<" "<<count0<<" "<<best.size()<<"\n";
  for(auto [mask,e]:best)cout<<mask<<" "<<e.cost<<" "<<e.code<<"\n";
 }
}