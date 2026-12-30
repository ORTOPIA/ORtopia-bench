// Exact directed lower Bellman recurrence for a fixed inventory feedback (admissible subpolicy only).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using I=long long;
using W=__int128_t;
constexpr I Z=10000000000LL,M=100000000LL,S=Z/200;
int main(int argc,char** argv){
 assert(argc==9);
 const I A=std::stoll(argv[1]),B=std::stoll(argv[2]),width=std::stoll(argv[3]),n=std::stoll(argv[4]),dlo=std::stoll(argv[5]),dhi=std::stoll(argv[6]),T=std::stoll(argv[7]);
 assert(A>0&&B>0&&0<width&&width<1000000&&dlo>=1&&dlo<=dhi&&100*dhi<=A&&T==37&&n<=50000);
 std::ofstream file(argv[8],std::ios::binary);assert(file.good()&&sizeof(std::int32_t)==4);
 std::vector<I> V(n+1),U(n+1);
 std::vector<W> prefix(n+1);
 std::vector<std::int32_t> orders(n+1);
 auto primitive=[&](I v)->W {assert(0<=v&&v<=n*S);return prefix[v/S]+W(v%S)*V[v/S];};
 I inherited=0;
 for(I t=1;t<=T;t++){
  prefix[0]=0;
  for(I j=1;j<=n;j++)prefix[j]=prefix[j-1]+W(S)*V[j-1];
  for(I j=0;j<=n;j++){
   const I y=S*j;
   auto lower=[&](I d){
    assert(dlo<=d&&d<=dhi);
    I l=(1000000-width)*d,h=(1000000+width)*d;
    I r=std::max(0LL,y-l),q=std::max(0LL,y-h);
    // First round expected sales down in 1e-10 units, then round revenue down in 1e-8 units.
    I sales=(W(2)*y*(h-l)-W(r)*r+W(q)*q)/(2*(h-l));
    assert(0<=sales&&sales<=y);
    I revenue=W(sales)*(A-100*d)*M/(W(Z)*B);
    I cont=(primitive(r)-primitive(q))/(h-l);
    assert(cont>=0&&revenue>=0);
    return revenue+cont;
   };
   I best=-1,act=-1;
   for(I offset:{-6,-4,-3,-2,-1,0,1,2,4}){
    I den=10*t+offset;
    I d=std::clamp((500*j+den/2)/den,dlo,dhi);
    I value=lower(d);
    if(value>best){act=d;best=value;}
   }
   if(j&&best<U[j-1]){
    // Retain the preceding action at an upward grid crossing if required.
    act=orders[j-1];best=lower(act);
    // A subunit of truncation can change the sum of floors. Use the valid previous
    // state bound by monotonicity of expected sales and continuation for this action.
    best=std::max(best,U[j-1]);inherited++;
   }
   assert(act>0&&act<=dhi&&best>=0&&(!j||U[j-1]<=best));
   U[j]=best;orders[j]=act;
  }
  file.write(reinterpret_cast<char*>(orders.data()),(n+1)*sizeof(std::int32_t));
  V.swap(U);
 }
 file.close();assert(file.good());
 std::cout<<V.back()<<" "<<inherited<<" "<<(n+1)*T<<"\n";
}

