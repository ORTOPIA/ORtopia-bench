#include <bits/stdc++.h>
using namespace std;
using I=long long;
using H=__int128;
using U=unsigned long long;
using W=unsigned __int128;
constexpr I B=10000000000000000LL;
constexpr I X0[6]={7758202000000LL,15700000000LL,-10000000000000LL,2255660000000LL,270000000LL,-10000000000000LL};
constexpr I mult[6]={1,100000,10000000000000LL,10,1000,10000000000000LL};
inline H square(H i){return i*i;}
inline I scaled(I x,I y){
 assert(y>0&&llabs(x)<=y);
 H k=H(x)*B;return I(k/y-(k<0&&k%y!=0));
}
extern "C" void bound(const I*data,int n,I c0,H*out, unsigned char *bits){
 H count=0,S=0,D=0,S2=0,D2=0,dist=0,low=0,upp=0,amb=0;
 H ix[2]={-1,-1},error[2]={H(1)<<120,H(1)<<120};
 H small[2][3]={};
 for(int i=0;i<n;i++){
  const I*r=data+20*i;
  W m=0;
  for(int k=0;k<6;k++)m+=W(square(H(r[8+k])*mult[k]-X0[k]));
  assert((m>>99)==0);
  // All REAL d,ret entries are from signed integer or exact rational schema.
  I b=scaled(r[16],r[17]),e=scaled(r[18],r[19]);
  I s=b+e; // B*(r_B+r_E) lies in [s,s+2].
  H f1=square(s),f2=square(H(s)+2),h=H(774)*B;
  H qmin=395*(s<=0 && s>=-2?0:min(f1,f2))/h;
  H qmax=(395*max(f1,f2)+h-1)/h;
  // lambda*B*D = 395*M/(8*10^10).
  H p=H(m)*395/80000000000LL;
  // After expansion: s_real^2/(2w)-s_real+4/395-lambda2-lambda1*D.
  H lo=H(c0)+qmin-(s+2)-p-1;
  H hi=H(c0)+1+qmax-s-p;
  assert(lo<=hi && hi-lo<=16);
  if(lo>0)low+=lo;
  if(hi>0)upp+=hi;
  if(lo<=0&&hi>0)amb++;
  int keep=lo>0;
  bits[i]=keep;
  I t=s/1000,u=(b-e)/1000;
  if(keep){
   assert(m<(W(1)<<92));
   count++;dist+=H(m);S+=t;D+=u;S2+=square(t);D2+=square(u);
  }
  H key=keep?lo:-lo;
  if(key<error[keep]){
    error[keep]=key;ix[keep]=i;small[keep][0]=H(m);small[keep][1]=t;small[keep][2]=u;
  }
 }
 H v[]={low,upp,count,dist,S,D,S2,D2,amb,
        ix[0],error[0],small[0][0],small[0][1],small[0][2],
        ix[1],error[1],small[1][0],small[1][1],small[1][2]};
 memcpy(out,v,sizeof(v));
}

