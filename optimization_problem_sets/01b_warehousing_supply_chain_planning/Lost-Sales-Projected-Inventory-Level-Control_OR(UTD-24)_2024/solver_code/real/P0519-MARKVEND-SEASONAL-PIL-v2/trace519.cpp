#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
constexpr int SCALE=1<<30;
struct Bounds{double l,h;};
struct Law{
 int n,maxk,p,occurs,tot; double mu,U0,hp,coeff[48];vector<int> data;
 void init(){
  maxk=data.back();n=data.size();tot=accumulate(data.begin(),data.end(),0);mu=double(tot)/n;hp=p*0.01+0.095394;
  occurs=count_if(data.begin(),data.end(),[](int v){return v>0;});
  assert(maxk<=46&&n<=23&&mu<=14&&hp<=100);
  for(int k=0;k<maxk;k++){int a=0;for(int v:data)a+=max(0,v-k);coeff[k]=double(a)/n;}
 }
 // e^(x) approximated by the first 49 Taylor terms at x/32 and 5 squares
 template<bool strict> double ell(double x)const{
  if(x<=0)return mu-x;
  double t=x;double z=coeff[maxk-1];
  for(int i=maxk-1;i>0;i--)z=coeff[i-1]+t*z/i;
  if(!strict)return z*exp(-t);
  double r=1;
  for(int i=48;i;i--)r=1+(t/32)*r/i;
  for(int i=0;i<5;i++)r=r*r;
  return z/r;
 }
 // Construct a PL potential by stochastic value iteration. No approximation assumption about its accuracy enters the proof.
 Bounds cert(double U,int N,bool accurate,ostream* sol=nullptr)const{
  assert(U>0&&U<=64&&N<=6144);double D=(U+mu)/N;
  vector<double>xp(N+1); vector<double>state(N+1),L(N+1),K((N+1)*N),V(N+1),A(N+1),W(N+1);
  
  auto exponential = [](double x){
    double r=1;
    for(int i=48;i;i--)r=1+(x/32)*r/i;
    for(int i=0;i<5;i++)r*=r;
    return r;
  };
  double factor=1.0,scaled[48];
  for(int j=0;j<maxk;j++){
    if(j)factor*=j;
    scaled[j]=coeff[j]/factor;
  }
  for(int i=0;i<=N;i++){
   double x=state[i]=D*i;
   xp[i]=exponential(x);double b=U+mu-(L[i]=ell<false>(x));
   for(int j=0;j<N;j++){
    double z=D*j;
    if(z<=b-x) K[i*N+j]=U-z;
    else if (z>=b)K[i*N+j]=0;
    else{
      double t=b-z,v=scaled[maxk-1];
      for(int k=maxk-1;k>0;k--)v=v*t+scaled[k-1];
      K[i*N+j]=t-mu+v*exp(-t);
    }
   }
  }
  double upper=0,lower=0;
  for(int k=0;k<35;k++){
   for(int j=0;j<N;j++)W[j]=(V[j+1]-V[j])/D-(j?(V[j]-V[j-1])/D:-1.0);
   upper=-100;lower=100;
   for(int i=0;i<=N;i++){
    double q=L[i]-U;
    for(int j=0;j<N;j++)q+=K[i*N+j]*W[j];
    A[i]=q;upper=max(upper,q-V[i]);lower=min(lower,q-V[i]);
   }
   if(upper-lower<1.e-10)break;
   for(int i=0;i<=N;i++)V[i]=A[i]-A[0];
  }
  if(!accurate)return {0.095394*(U-mu)+hp*lower,0.095394*(U-mu)+hp*upper};
  // Represent v(x)=-x+sum w[j]*(x−jD)^+, nonnegative dyadic weights with sum <=1.
  int used=0;int start=0;
  if(sol)*sol<<setprecision(17)<<U<<" "<<N<<" ";
  for(int j=0;j<N;j++){
   int next=max(used,min(SCALE,int(llround((1+(V[j+1]-V[j])/D)*SCALE))));
   W[j]=double(next-used)/SCALE;
   if(sol)*sol<<next-used<<" ";
   used=next;
  }
  // Recompute every residual endpoint independently of the approximate transition table.
  for(int i=0;i<=N;i++){
   double x=state[i],l=ell<true>(x),b=U+mu-l;
   double hx=l-U,vx=-x, eb=exponential(b);
   for(int j=0;j<N;j++)if(W[j]>0){
    double z=state[j];
    double t=b-z;
    // E[(U + (x-D)^+ - E[(x-D)^+] - z)^+] = max(U-z, J(max(b-z,0))).
    double expected;
    if(t>=x) expected=U-z;
    else if(t<=0) expected=max(0.,U-z);
    else{
      double v=scaled[maxk-1];
      for(int k=maxk-1;k>0;k--)v=v*t+scaled[k-1];
      expected=max(U-z,t-mu+v*xp[j]/eb);
    }
    hx+=W[j]*expected;
    if(i>j)vx+=W[j]*(x-z);
   }
   A[i]=hx;V[i]=vx;
  }
  upper=-100;lower=100;
  for(int i=0;i<=N;i++){
   double r=A[i]-V[i];upper=max(upper,r);
   if(i<N){
    double d=A[i+1]-A[i],e=i?A[i]-A[i-1]:-D,f=(i+1<N?A[i+2]-A[i+1]:0);
    double c=max(0.,d-e),k=max(0.,f-d);
    // Two supporting secants from adjacent intervals.
    double slack=c+k>0?c*k/(c+k):0;
    lower=min(lower,min(r,A[i+1]-V[i+1])-slack);
   }
  }
  return {0.095394*(U-mu)+hp*(lower-1.e-7),0.095394*(U-mu)+hp*(upper+1.e-7)};
 }
 string replay(int index,double u,double radius,int N)const{
  ostringstream out;out<<setprecision(17);
  if(N==0){
   assert(u==0&&(95394LL+10000LL*p)*occurs<=95394LL*n);
   double cost=mu*p/100;
   out<<index<<" "<<N<<" 0 0 "<<cost<<" "<<cost<<" 0 0 0 0";return out.str();
  }
  double l=round((u-radius)*1.e8)/1.e8,r=round((u+radius)*1.e8)/1.e8;
  auto L=cert(l,N,true),M=cert(u,N,true),R=cert(r,N,true);
  out<<index<<" "<<N<<" "<<l<<" "<<u<<" "<<r<<" "<<L.l<<" "<<L.h<<" "<<M.l<<" "<<M.h<<" "<<R.l<<" "<<R.h;
  return out.str();
 }
 string solve(int index,int initial,int limit)const{
  ostringstream log;log<<setprecision(17);
  if((95394LL+10000LL*p)*occurs<=95394LL*n){double cost=mu*p/100;log<<index<<" "<<0<<" "<<cost<<" "<<cost<<" "<<0<<" "<<0;return log.str();}
  double u=max(U0,.01),r=0.08*max(1.,u);
  for(int k=0;k<3&&initial!=-1;k++){
   double rem=min(r,u*.45);
   double b=cert(u,52,false).h,l=cert(u-rem,52,false).h,h=cert(u+rem,52,false).h;
   double d=max(1.e-10,h+l-b-b);
   u=clamp(u+clamp(.5*rem*(l-h)/d,-2.*rem,2.*rem),.0001,50.);
   r=clamp(rem*sqrt(.006*b/d),.0001,.15*max(1.,u));
  }
  u=round(u*1.e8)/1.e8;
  r=min(r,.45*u);
  if(initial==-1){
   initial=384;
   double a=0,b=min(60.,1.5*U0+0.5);
   for(int k=0;k<24;k++){
    double v1=(a*2+b)/3,v2=(a+b*2)/3;
    if(cert(v1,112,false).h<=cert(v2,112,false).h)b=v2;else a=v1;
   }
   u=round((a+b)*.5e8)/1.e8;
   double target=1.0035*cert(u,112,false).h;
   a=0;b=min(u*.95,63.-u);
   for(int k=0;k<12;k++){
    double dx=(a+b)/2;
    if(max(cert(u-dx,112,false).h,cert(u+dx,112,false).h)<target)a=dx;else b=dx;
   }
   r=min((a+b)/2,63.-u);
  }
  int N=initial;double lb=0,ub=1e8;int leftok=0,rightok=0;
  double left=0,right=0;
  for(;;){
   auto mid=cert(u,N,true);
   ub=mid.h;
   left=round((u-r)*1.e8)/1.e8;right=round((u+r)*1.e8)/1.e8;
   auto l=cert(left,N,true),h=cert(right,N,true);
   leftok=l.l>ub;rightok=h.l>ub;
   lb=mid.l-max((u-left)/(right-u)*(h.h-mid.l),(right-u)/(u-left)*(l.h-mid.l))-1.e-7;
   if((leftok&&rightok&&ub-lb<lb*.0098)||N>=limit)break;
   N*=2;
  }
  if(initial==96&&(!leftok||!rightok||ub-lb>=lb*.0098))return solve(index,-1,1536);
  log<<index<<" "<<N<<" "<<lb<<" "<<ub<<" "<<u<<" "<<r<<" "<<leftok<<" "<<rightok;
  return log.str();
 }
};
int main(int argc,char**argv){
 ifstream in("laws519.txt");vector<Law> all;Law q;
 while(in>>q.p>>q.U0>>q.n){
  q.data.resize(q.n);for(int&v:q.data)in>>v;q.init();all.push_back(q);
 }
 assert(all.size()==6887);int size=atoi(argv[1]),init=atoi(argv[2]),limit=atoi(argv[3]);
 vector<int> order;vector<pair<double,double>> runs(6887);vector<int> ns(6887);
 if(string(argv[1])=="resume" || string(argv[1])=="replay" || string(argv[1])=="retry"){
  ifstream req(argv[2]);string ln; int i,N,a,b;double l,h,u,r;
  while(getline(req,ln)){istringstream row(ln);row>>i>>N>>l>>h>>u>>r;
   if(string(argv[1])=="retry"&&!N)continue;
   order.push_back(i);runs[i]={u,r};ns[i]=N;
  }
  size=order.size();
 }
 int count=0;double st=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic,8) num_threads(1)
 for(int j=0;j<size;j++){
  int i=order.empty()?(j*3127)%6887:order[j];
  string output;
  if(string(argv[1])=="replay")output=all[i].replay(i,runs[i].first,runs[i].second,ns[i]);
  else if(string(argv[1])=="retry")output=all[i].solve(i,-1,6144);
  else if(string(argv[1])=="resume")output=all[i].solve(i,96,384);else output=all[i].solve(i,init,limit);
  #pragma omp critical
  {cout<<output<<"\n";if(++count%50==0){cerr<<count<<" elapsed "<<omp_get_wtime()-st<<"\n";cout.flush();}}
 }
 cerr<<"elapsed "<<omp_get_wtime()-st<<"\n";
}
