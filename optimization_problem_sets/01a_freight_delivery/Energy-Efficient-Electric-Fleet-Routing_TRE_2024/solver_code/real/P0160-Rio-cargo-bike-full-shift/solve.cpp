#include<bits/stdc++.h>
using namespace std;
using code=__uint128_t;
using ll=long long;
const int N=19, INF=1000000000, R=1<<N;
int n,q[N],wt[R],serv[24],watts[24],setup,cut,speed0,speed1,c0,c1,d[24][24];
struct Fleet {int st,back,fin,cap,b,low,ter,p;} vans[3];
struct L{int t,e,a,index;};
struct Step{int node,prev,charge,used;};
struct Visit{L state;int from;};
int backcost[3][R],predecessor[R];
long long states;
void calc(int v, int scope=R-1,bool trace=false,bool noCharge=false){
 const auto &a=vans[v];int den=5*a.p,maxload=a.b-a.low;
 vector<vector<L>> buckets(size_t(R)*N);
 vector<Step> log;log.push_back({0,-1,0,0});
 int bestTrace=-1;
 int *result=backcost[v];fill(result,result+R,INF);result[0]=0;
 for(int mask=0;mask<R;mask++){
  if(wt[mask]>a.cap||(mask&~scope))continue;
  vector<L> det[3];vector<Visit> queue;
  if(mask==0)queue.push_back({L{a.st,0,maxload,0},0});
  for(int j=mask;j;j&=j-1){
   int b=__builtin_ctz(j);
   vector<L> release;
   release.swap(buckets[N*mask+b]);
   for(auto z:release)queue.push_back({z,b+1});
  }
  for(size_t pos=0;pos<queue.size();pos++){
   auto [label,i]=queue[pos];
   auto [s,c,b,ix]=label;states++;
   for(int period=0;period<=1;period++){
    int allowed=b;
    int margin=(s<cut?int(((cut-s)*1LL*den-1)/18)+maxload-c:-1);
    if(!period)allowed=min(allowed,margin);
    if(period&&margin>=b)continue; // same charging possibilities with strictly cheaper early arc
    if(allowed<0)continue;
    int speed=period?speed1:speed0,rate=period?c1:c0;
    for(int charge=0;charge<=1;charge++){
     if(charge&&(watts[i]==0||noCharge||allowed>=maxload))continue;
     int freecap=charge?maxload:allowed;
     auto extend=[&](int to,int newMask,int mode){
      int delta=d[i][to]*rate,e=c+delta,avail=freecap-delta;
      if(avail<0)return;
      int time=s+serv[i]+(charge?setup:0)+(d[i][to]+speed-1)/speed;
      if(time>a.back||18LL*max(0,e-maxload)>1LL*(a.back-time)*den)return;
      int entry=trace?int(log.size()):0;
      if(mode==-1){
       if(e>=result[mask]||18LL*max(0,e+a.ter-a.b)>1LL*(a.fin-time)*den)return;
       result[mask]=e;
       if(trace&&mask==scope)bestTrace=entry;
      }else{
       auto &ls=mode==0?buckets[N*newMask+to-1]:det[mode-1];
       for(const auto &z:ls)if(z.t<=time&&z.e<=e&&z.a>=avail)return;
       for(int j=int(ls.size())-1;j>=0;j--)if(ls[j].t>=time&&ls[j].e>=e&&ls[j].a<=avail){ls[j]=ls.back();ls.pop_back();}
       L np{time,e,avail,entry};ls.push_back(np);
       if(mode>0)queue.push_back({np,to});
      }
      if(trace)log.push_back({to,ix,charge,delta});
     };
     if(i!=0&&mask!=0)extend(0,mask,-1);
     for(int u=scope^mask;u;u&=u-1){
      int j=__builtin_ctz(u);
      if(q[j]+wt[mask]<=a.cap)extend(j+1,mask|(1<<j),0);
     }
     if(noCharge)continue;
     if(i)extend(0,mask,1);
     for(int j=1;j<=2;j++)if(i!=N+j)extend(N+j,mask,1+j);
    }
   }
  }
 }
 cerr<<"states "<<v<<" "<<states<<" trace "<<trace<<" noCharge "<<noCharge<<endl;
 if(trace){
  assert(bestTrace>=0);
  vector<Step> path;
  for(int j=bestTrace;j>=0;j=log[j].prev)path.push_back(log[j]);
  reverse(path.begin(),path.end());
  vector<int> add(path.size(),0);int level=maxload;
  for(int j=0;j+1<int(path.size());j++){
   if(path[j+1].charge){
    int need=0;
    for(int t=j+1;t<int(path.size());t++){
     if(t>j+1&&path[t].charge)break;
     need+=path[t].used;
    }
    add[j]=max(0,need-level);
   }
   level+=add[j]-path[j+1].used;
   assert(level>=0);
  }
  cout<<result[scope];
  for(int i=0;i<int(path.size());i++)cout<<" "<<path[i].node<<" "<<add[i];
  cout<<"\n";
 }
}
array<int,5> combine(){
 int best=INF,ni=-1,nj=-1,nk=-1,ct=0;
 for(int i=1;i<R;i++)if(wt[i]<=vans[0].cap&&wt[i]+vans[1].cap+vans[2].cap>=wt[R-1]&&backcost[0][i]<INF){
  int rest=(R-1)^i;
  for(int j=rest;j;j=(j-1)&rest){
   int k=rest^j;
   if(backcost[1][j]>=INF||backcost[2][k]>=INF)continue;
   ct++;int c=backcost[0][i]+backcost[1][j]+backcost[2][k];
   if(c<best){best=c;ni=i;nj=j;nk=k;}
  }
 }
 return {best,ni,nj,nk,ct};
}
int main(){
 cin>>n;assert(n==N);for(auto &i:q)cin>>i;
 for(int i=0;i<=n+2;i++)cin>>serv[i];
 for(int i=0;i<=n+2;i++)cin>>watts[i];
 cin>>setup>>cut>>speed0>>speed1>>c0>>c1;
 for(int i=0;i<=n+2;i++)for(int j=0;j<=n+2;j++)cin>>d[i][j];
 for(auto &a:vans)cin>>a.st>>a.back>>a.fin>>a.cap>>a.b>>a.low>>a.ter>>a.p;
 assert(cin);
 for(int m=1;m<R;m++)wt[m]=wt[m&(m-1)]+q[__builtin_ctz(m)];
 
 for(int v=0;v<3;v++)calc(v);
 auto opt=combine();
 cerr<<"energy lower "<<opt[0]<<" partitions "<<opt[4]<<endl;
 assert(opt[0]<INF);
 for(int v=0;v<3;v++)calc(v,R-1,false,true);
 auto test=combine();
 cout<<opt[0]<<" "<<opt[0]<<" "<<test[0]<<" "<<test[4]<<" "<<opt[4]<<"\n";
 for(int i=0;i<3;i++)calc(i,opt[i+1],true);
}