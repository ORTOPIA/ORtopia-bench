#include<bits/stdc++.h>
using namespace std;
struct P{int c,t;};
struct Bag:vector<P>{
 void add(int c,int t){
  if(t>14378||c>588)return;
  for(auto z:*this)if(z.c<=c&&z.t<=t)return;
  for(int l=0;l<(int)size();)if(c<=at(l).c&&t<=at(l).t)at(l)=back(),pop_back();else ++l;
  push_back({c,t});
 }
 int best(int lim=14378) const {int v=10000;for(auto z:*this)if(z.t<=lim)v=min(v,z.c);return v;}
};
const int K=13;
int a[K][K],b[K][K],n,N,p[40],q[40],w[40],due[40],ord[40],index0[K],loads[1<<17],maxwt[1<<17],last[1<<17];
vector<Bag> F;
Bag& f(int x,int m,int y){return F[(m*K+x)*K+y];}
void combine(Bag& z,const Bag& g,const Bag& h,int c,int t){
 for(auto u:g)for(auto v:h)z.add(u.c+v.c+c,u.t+v.t+t);
}
vector<int> freebase,freeD;
void local(){
 F.resize(K*K*N);
 for(int i=0;i<K;i++)for(int j=0;j<K;j++){
  int u;cin>>u;while(u--){int c,t;cin>>c>>t;f(i,0,j).add(c,t);}
  a[i][j]=f(i,0,j).best();
 }
 freebase.assign(N,10000);freeD.assign(N,10000);freebase[0]=0;
 vector<int> single(N,10000);
 for(int m=1;m<N;m++){
  int e=__builtin_ctz(m),k=m^(1<<e);
  loads[m]=loads[k]+w[e];maxwt[m]=max(maxwt[k],w[e]);last[m]=max(last[k],due[e]);
  vector<array<Bag,8>> aux(n);
  for(int sub=m;sub;sub=(sub-1)&m){
   int tail=m^sub;
   for(int j=sub;j;j&=j-1){
    int r=__builtin_ctz(j);
    auto &inside=f(p[r],sub^(1<<r),q[r]);
    if(!tail)single[m]=min(single[m],inside.best(due[r]-120*w[r]));
    for(int y=0;y<8;y++)combine(aux[r][y],inside,f(q[r],tail,y),0,120*w[r]);
   }
  }
  for(int i=0;i<K;i++)for(int y=0;y<8;y++)for(int j=m;j;j&=j-1){
    int r=__builtin_ctz(j);
    combine(f(i,m,y),f(i,0,p[r]),aux[r][y],0,0);
  }
  for(int sub=m;sub;sub=(sub-1)&m)if(sub&(m&-m))freebase[m]=min(freebase[m],freebase[m^sub]+single[sub]);
 }
 int u=p[n],v=q[n];
 for(int m=0;m<N;m++){
  int dc=10000;
  for(int sub=m;;sub=(sub-1)&m){
   for(int j=0;j<8;j++)for(auto x:f(u,sub,j))for(auto y:f(j,0,v))if(x.t+y.t+120*w[n]<=due[n])
    dc=min(dc,freebase[m^sub]+x.c+y.c);
   if(!sub)break;
  }
  freeD[m]=dc;
 }
 cerr<<"forests "<<freebase[N-1]<<" D "<<freeD[N-1]<<" "<<clock()*.001/1000<<endl;
}
int phase(int i){return p[i]==8?0:(p[i]==12?2:1);}
vector<int> block(vector<int> ids,bool ab,int cutoff){
 int M=ids.size(),J=1<<M;
 int W=0;for(int j:ids)W+=w[j];
 assert(W<=60);
 vector<vector<Bag>>dp(J*M);vector<int> r(N,10000);
 for(int h=0;h<J-1;h++){
  int left=W,stage=0;for(int j=0;j<M;j++)if((h>>j)&1)left-=w[ids[j]];else stage=max(stage,phase(ids[j]));
  for(int i=0;i<M;i++){
   int u=ids[i];if(h>>i&1||phase(u)!=stage)continue;
   int hh=h|(1<<i);
   auto &dst=dp[hh*M+i];if(dst.empty())dst.resize(N);
   if(!h){
    for(int m=0;m<N;m++)if(maxwt[m]<=60-left)
     for(auto z:f(p[u],m,q[u]))if(z.c<=cutoff&&z.t+180+120*w[u]<=due[u])dst[m].add(z.c,z.t+180+120*w[u]);
   } else for(int j=0;j<M;j++){
    auto &src=dp[h*M+j];if(src.empty())continue;
    int v=ids[j];
    for(int m=0;m<N;m++)if(!src[m].empty()){
     Bag temp;
     combine(temp,src[m],f(p[u],0,p[v]),0,120*w[u]);
     if(temp.empty())continue;
     int rem=N-1-m;
     for(int k=rem;;k=(k-1)&rem){
      if(maxwt[k]<=60-left)
      for(auto z:f(q[v],k,q[u]))for(auto e:temp)
       if(z.c+e.c<=cutoff&&z.t+e.t<=due[u])dst[m|k].add(z.c+e.c,z.t+e.t);
      if(!k)break;
     }
    }
   }
  }
  if(h)for(int j=0;j<M;j++)vector<Bag>().swap(dp[h*M+j]);
 }
 for(int i=0;i<M;i++){
   auto &z=dp[(J-1)*M+i];if(z.empty())continue;
   for(int m=0;m<N;m++)r[m]=min(r[m],z[m].best());
 }
 cerr<<"block "<<M<<" cap "<<W<<" min "<<r[0]<<" "<<clock()*.001/1000<<endl;
 return r;
}
vector<int> merge0(const vector<int>&x,const vector<int>&y){
 vector<int> z(N,10000);for(int m=0;m<N;m++){
  for(int l=m;;l=(l-1)&m){z[m]=min(z[m],x[l]+y[m^l]);if(!l)break;}
 }return z;
}
int main(){
 int total;cin>>n>>total;N=1<<n;
 for(int i=0;i<total;i++)cin>>p[i]>>q[i]>>w[i]>>due[i]>>ord[i];
 local();vector<int> ab,c;
 for(int i=n+1;i<total;i++)(p[i]==12?c:ab).push_back(i);
 vector<int>A=block(ab,true,342),C=block(c,false,165);
 int best=10000;
 for(int mask=0;mask<N;mask++){
   bool portal=false;
   for(int j=0;j<n;j++)if((mask>>j&1)&&q[j]==3)portal=true;
   if(!portal)freeD[mask]+=3;
 }
 auto combineBlocks=[&](const vector<int>&X,const vector<int>&Y){
   int ans=10000;auto Z=merge0(X,freeD);
   for(int m=0;m<N;m++)ans=min(ans,Z[m]+Y[N-1-m]);
   return ans;
 };
 best=combineBlocks(A,C);cout<<"normal "<<best<<" "<<A[0]<<" "<<C[0]<<endl;
 for(int j=0;j<5;j++)if(w[c[j]]<=2){
   auto ca=c;ca.erase(ca.begin()+j);auto ac=ab;ac.push_back(c[j]);
   auto one=block(ac,true,342),other=block(ca,false,165);
   int sub=combineBlocks(one,other);cout<<"partial "<<ord[c[j]]<<" "<<sub<<" "<<one[0]<<" "<<other[0]<<endl;
   best=min(best,sub);
 }
 int split=A[0]+74*2+171;
 best=min(best,split);cout<<"split "<<split<<endl<<"bound "<<min(best,583)<<endl;
}

