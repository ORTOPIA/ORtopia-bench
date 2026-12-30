#include <cmath>
#include <cstdint>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
using I=long long;
using L=__int128_t;
constexpr I A=10000,S=100000000000LL;
I B,P,D;
bool ok(I g,I d,bool upper){
    const I r=d*D;
    if(g>=S) return upper?r>=0:r<=0;
    if(g*(A+B)<=-B*S)return upper?r>=-g:r<=-g;
    L rhs=B*(S+2*P+g)-A*r;
    L sq=4*L(B)*B*(S+P)*(P+g);
    return upper?(rhs<=0||sq>=rhs*rhs):(rhs>=0&&sq<=rhs*rhs);
}
I step(I g,bool upper){
    assert(-S<g&&g<2*S);
    double h;
    if(g>=S)h=0;
    else if(g*(A+B)<=-B*S)h=-double(g);
    else h=double(B)/A*(S+2*P+g-2*sqrt(double(S+P)*(P+g)));
    I d=upper?I(ceil(h/D)):I(floor(h/D));
    if(!ok(g,d,upper)) d+=upper?1:-1;
    assert(ok(g,d,upper));
    return d;
}
I solve(bool upper,int capacity,int days,bool penalty,int nstep,string prefix,bool record,I sn,I sd){
    vector<I> v(capacity+1);
    ofstream file;
    if(record&&!upper)file.open(prefix+".bin",ios::binary);
    for(int t=0;t<nstep;t++){
        if(penalty&&(t==0||t==3*nstep/7)){
            const int goal=t?15:27;
            for(int i=0;i<=capacity;i++){
                I loss=max(0,goal-capacity+i)*sn*S;
                v[i]-=(loss+(upper?0:sd-1))/sd;
            }
        }
        if(file.is_open())file.write((char*)v.data(),(capacity+1)*sizeof(I));
        I prev=v[0],prevd=0;
        for(int i=1;i<=capacity;i++){
            I g=v[i]-prev;
            I d0=step(g,upper);
            I d1=step(g+d0-prevd,upper);
            I inc=upper?max(d0,d1):min(d0,d1);
            assert(ok(g,inc,upper)&&ok(g+inc-prevd,inc,upper));
            prev=v[i];prevd=inc;v[i]+=inc;
        }
    }
    if(file.is_open()){
      file.write((char*)v.data(),(capacity+1)*sizeof(I));file.close();assert(file.good());
    }
    return v.back();
}
int main(int argc,char**argv){
    assert(argc==9);
    B=atoll(argv[1]);D=atoll(argv[2]);P=B*(S/A);
    assert(B>0&&B<=2000&&D%21==0&&D<=210);
    int c=atoi(argv[3]),t=atoi(argv[4]),record=atoi(argv[5]);
    I sn=atoll(argv[6]),sd=atoll(argv[7]);
    int n=t*1682*(D/21);
    for(bool up:{false,true})cout<<solve(up,c,t,t==7,n,argv[8],record,sn,sd)<<' ';
    cout<<n<<endl;
}
