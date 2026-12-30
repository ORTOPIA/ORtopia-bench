#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
 int n,m;cin>>n>>m;
 vector<pair<int,int>> E(m);
 vector<vector<int>> adj(n);
 vector<int>d(n);
 for(auto&[u,v]:E){
  cin>>u>>v;d[u]++;d[v]++;
  if(u!=v)adj[u].push_back(v),adj[v].push_back(u);
 }
 vector<int>X(n);
 ifstream fin("prior197.txt");
 for(int&i:X)fin>>i;
 auto score=[&](const vector<int>& x){
  ll z=-m;for(int i=0;i<n;i++)z+=x[i]*d[i];
  ll c=0;for(auto [u,v]:E)c+=x[u]!=x[v];
  return z*z+2LL*m*c-1LL*m*m;
 };
 long seed=atol(argv[1]);
 mt19937 rng(seed);
 uniform_real_distribution<double> roll(0,1);
 vector<int>inc=X;
 ll ans=score(X);
 string out="moves197_"+to_string(seed)+".txt";
 int ceiling=atoi(argv[2]);
 vector<int>ord(n);iota(ord.begin(),ord.end(),0);
 for(int round=0;round<ceiling;round++){
  X=inc;
  int size=round%6==0?1:(1<<(1+rng()%7));
  shuffle(ord.begin(),ord.end(),rng);vector<int>group(n,-1),members,base;
  for(int v:ord)if(group[v]<0){
   int g=base.size();base.push_back(v);
   members.clear();members.push_back(v);group[v]=g;
   for(int j=0;j<(int)members.size()&&(int)members.size()<size;j++){
    int u=members[j];
    if(adj[u].empty())continue;
    int start=rng()%adj[u].size();
    for(int l=0;l<(int)adj[u].size()&&(int)members.size()<size;l++){
     int q=adj[u][(start+l)%adj[u].size()];
     if(X[u]==X[q]&&group[q]<0&&(l<11||roll(rng)<.12)){
      group[q]=g;members.push_back(q);
     }
    }
   }
  }
  int ng=base.size();vector<int>col(ng),Q(ng),w(ng),gs(ng);
  vector<vector<int>> A(ng);vector<double>temp(ng);
  iota(gs.begin(),gs.end(),0);
  ll z=-m;
  for(int u=0;u<n;u++)Q[group[u]]+=d[u],z+=d[u]*X[u];
  for(int g=0;g<ng;g++)col[g]=X[base[g]];
  for(auto [i,j]:E)if(group[i]!=group[j]){
   int a=group[i],b=group[j];A[a].push_back(b);A[b].push_back(a);
   w[a]+=1-2*col[b];w[b]+=1-2*col[a];
  }
  double scale=0.14500000000000002+roll(rng)*0.62;
  for(int g=0;g<ng;g++)temp[g]=scale*sqrt(double(A[g].size())+1.);
  ll current=ans;
  vector<int>bestcol=col;
  for(int day=0;day<48;day++){
   shuffle(gs.begin(),gs.end(),rng);
   double phi=pow(max(0.,1.-day/41.),2);
   for(int g:gs){
    int q=1-2*col[g];ll a=q*Q[g],delta=(2*z+a)*a+2LL*m*q*w[g];
    if(delta>0&&(phi==0||roll(rng)>=exp(-double(delta)/(2*m*phi*temp[g]))))continue;
    current+=delta;z+=a;col[g]+=q;
    for(int h:A[g])w[h]-=2*q;
    if(current<ans){ans=current;bestcol=col;}
   }
  }
  for(int i=0;i<n;i++)inc[i]=bestcol[group[i]];
  assert(ans==score(inc));
  if(round%20==0||round+1==ceiling){
   ofstream f(out);f<<ans<<endl;for(int a:inc)f<<a<<" ";f<<endl;
   cout<<round<<" "<<ans<<endl;
  }
 }
}
