#include<bits/stdc++.h>
using namespace std;
int T[54][54],F[54][54],w[54],al[54],b[54],h[54];
struct Seq{int x[53],a[54];};
int score(const Seq&u){
 int i=0,t=0,v=0,load=0,flight=0,rem=0,ft=0,leg1=0;
 for(int k=0;k<53;k++){
  int j=u.x[k];
  if(j<0){
   if(flight)return 1000000000;
   j=-j;if(w[j]>4700)return 1000000000;
   flight=j;rem=u.a[j];leg1=ft=F[i][j];load+=w[j];
   v+=al[j]*max(0,t+ft-h[j])+96*ft;
   continue;
  }
  int s=T[i][j],earliest=t+s;
  v+=32*s;
  if(flight){
   if(!rem||j==53||u.x[k+1]<0){
    int leg=F[flight][j];
    if(leg1+leg>3760)return 1000000000;
    earliest=max(earliest,t+ft+leg);
    v+=96*leg;flight=0;
   }else{ft-=s;rem--;}
  }
  if(j==53){while(++k<53)v+=b[abs(u.x[k])];break;}
  i=j;t=earliest;v+=al[j]*max(0,t-h[j]);load+=w[j];
 }
 return load>64926?1000000000:v;
}
int main(int argc,char**argv){
 for(auto&u:T)for(auto&v:u)cin>>v;
 for(auto&u:F)for(auto&v:u)cin>>v;
 Seq x={};for(int i=1;i<=52;i++)cin>>w[i]>>al[i]>>b[i]>>h[i]>>x.a[i];for(int&i:x.x)cin>>i;
 int best=score(x);Seq record=x;
 mt19937 g(atoi(argv[1]));
 for(int e=0;e<390;e++){
  Seq z=e%9?record:x;int value=score(z);
  double heat=4000+(g()%34000);
  for(int it=0;it<325000;it++){
   Seq y=z;int bound=int(find(z.x,z.x+53,53)-z.x); int i=g()%(bound+1),j=g()%53,r=g()%14;
   if(i>j)swap(i,j);
   if(r==10 && i+2<j){rotate(y.x+i,y.x+i+2,y.x+j+1);}
   else if(r==11 && i+1<j){int a=-y.x[i],bb=-y.x[j]; if(abs(a)!=53&&abs(bb)!=53)y.x[i]=bb,y.x[j]=a;}
   else if(!r)reverse(y.x+i,y.x+j+1);
   else if(r<3)swap(y.x[i],y.x[j]);
   else if(r==3){int k=1+g()%52;y.a[k]=g()%5;}
   else if(r==4){int k=g()%53;if(abs(y.x[k])!=53)y.x[k]*=-1;}
   else{
    int k;
    if(g()&1)rotate(y.x+i,y.x+i+1,y.x+j+1),k=j;
    else rotate(y.x+i,y.x+j,y.x+j+1),k=i;
    if(abs(y.x[k])!=53&&g()%2)y.x[k]*=-1;
   }
   int next=score(y);
   if(next<=value||exp((value-next)/heat)>g()/4294967296.)z=y,value=next;
   if(value<best)best=value,record=z;
   heat*=.999984;
  }
  if(e%10==0){cerr<<e<<" "<<best<<endl;ofstream now(string(argv[1])+".track");now<<best<<" ";for(int i:record.x)now<<i<<" ";for(int i:record.a)now<<i<<" ";now<<endl;}
 }
 cout<<best<<" ";for(int i:record.x)cout<<i<<" ";for(int i:record.a)cout<<i<<" ";cout<<endl;
}


