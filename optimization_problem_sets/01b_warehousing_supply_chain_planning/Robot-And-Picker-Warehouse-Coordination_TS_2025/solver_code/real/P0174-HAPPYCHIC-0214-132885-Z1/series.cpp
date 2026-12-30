#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using ll=long long;
constexpr int O=58,S=358,R=22,P=20,H=660;
int D[S+2][S+2],work[R+1][S+1];
struct Seq{int p,n,r[R];};
struct Route{Seq L[S+1];};
Route init;
int active[S],best=1e9;
int score(const Route&v,double &sum,int cutoff){
 int last[R+1]={},t[R+1]={},lastp[P]={},tp[P]={};
 for(int j=1;j<=S;j++){
  auto&a=v.L[j];int p=a.p;int now=tp[p]+D[lastp[p]][j];
  for(int i=0;i<a.n;i++){
   int r=a.r[i];now=max(now,t[r]+D[last[r]][j])+work[r][j];last[r]=j;t[r]=now;
  }
  if(now>cutoff+7000)return 1e9;
  tp[p]=now;lastp[p]=j;
 }
 int cp=0;sum=0;
 for(int r=1;r<=R;r++){int val=t[r]+D[last[r]][S+1];sum+=val;cp=max(cp,val);}
 return cp;
}
void improve(int id,int limit){
 mt19937 rng(id*314159+atoi(getenv("ORT_SEED")));
 Route v=init,win=init;double sum=0,bestobj=1e9;int cp=score(v,sum,1e9);bestobj=cp;
 auto random=[&](int n){return int((1LL*rng()*n)>>32);};
 double power=.00008+.0004*(id%6);
 for(int k=0;k<limit;k++){
  if(k==limit/2){v=win;cp=score(v,sum,1e9);}
  double temp=(atoi(getenv("ORT_HEAT"))+9*(id%7))*pow(.001,double(k%(limit/2))/(limit/2));
  int j=random(S)+1;auto &a=v.L[j];auto b=a;int mode=random(20);
  int j2=0,p2=-1;
  if(mode<=4){
   a.p=random(P);if(a.p==b.p)continue;
  }else if(mode<=9){
   int d=(mode<9?19:120);
   j2=min(S,max(1,j+random(d*2+1)-d));
   if(j2==j||a.p==v.L[j2].p)continue;
   p2=v.L[j2].p;swap(a.p,v.L[j2].p);
  }else if(a.n>=2){
   int u=random(a.n),z=(mode<=16?random(a.n):min(a.n-1,u+1));if(u==z)continue;
   if(mode<=13){int g=a.r[u];while(u!=z){int v2=u+(z>u?1:-1);a.r[u]=a.r[v2];u=v2;}a.r[z]=g;}
   else swap(a.r[u],a.r[z]);
  }else continue;
  double alt=0;int dist=score(v,alt,cp);
  double diff=(dist-cp)+power*(alt-sum);
  if(dist<cp||diff<0||diff<-temp*log((rng()+1.)/4294967297.)){
   cp=dist;sum=alt;
   if(cp<bestobj){
    bestobj=cp;win=v;
    #pragma omp critical
    if(cp<best){
     best=cp;
     ofstream f("next.out");
     for(int j=1;j<=S;j++){auto &a=v.L[j];f<<a.p;for(int i=0;i<a.n;i++)f<<" "<<a.r[i];f<<"\n";}
     f.close();rename("next.out","route174.out");
     cout<<"best "<<best<<" at "<<k<<" by "<<id<<endl;
    }
   }
  }else {a=b;if(j2)v.L[j2].p=p2;}
 }
}
struct Group{
 bitset<656> sku;bitset<366> shelf;int w,v;
};
Group g[O];int cutoff;ofstream sink;
long long visited=0;
void rec(Group a,int l,int q,ll mask){
 for(int i=l;i<O;i++){
  Group v=a;v.w+=g[i].w;v.v+=g[i].v;
  if(v.w>72000||v.v>552960)continue;
  v.sku|=g[i].sku;
  int cost=v.sku.count()*H;
  if(cost+5330>=cutoff)continue;
  v.shelf|=g[i].shelf;int last=0;
  for(size_t j=v.shelf._Find_first();j<v.shelf.size();j=v.shelf._Find_next(j)){
   cost+=D[last][j];last=j;
   if(cost>=cutoff)break;
  }
  cost+=D[last][S+1];
  if(cost>=cutoff)continue;
  ll code=mask|(1LL<<i);
  sink<<code<<" "<<cost<<"\n";visited++;
  if(q<5)rec(v,i+1,q+1,code);
 }
}
int main(int argc,char**argv){
 ifstream f("robot174.dat");
 for(auto&r:D)for(int& x:r)f>>x;
 for(auto&r:work)for(int& x:r)f>>x;
 for(int j=1;j<=S;j++){auto&a=init.L[j];f>>a.p>>a.n;for(int i=0;i<a.n;i++)f>>a.r[i];}
 for(auto&a:g){
  int n;f>>a.w>>a.v>>n;
  for(int i=0;i<n;i++){int u,r;f>>u>>r;a.sku.set(u);a.shelf.set(r);}
 }
 assert(f.good());
 if(string(argv[1])=="groups"){
  cutoff=atoi(argv[2]);sink.open("group174.out");Group a{};rec(a,0,0,0);cout<<visited<<" groups\n";
 }else{
  if(argc>4){ifstream raw(argv[4]);for(int j=1;j<=S;j++){auto &a=init.L[j];raw>>a.p;for(int i=0;i<a.n;i++)raw>>a.r[i];}assert(raw.good());}
  double initSum=0;best=score(init,initSum,100000000);int trials=atoi(argv[2]),steps=atoi(argv[3]);
  #pragma omp parallel for num_threads(1) schedule(dynamic,1)
  for(int i=0;i<trials;i++)improve(i,steps);
 }
}
