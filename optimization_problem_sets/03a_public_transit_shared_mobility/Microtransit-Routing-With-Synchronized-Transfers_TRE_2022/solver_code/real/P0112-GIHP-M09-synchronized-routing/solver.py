import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time


NATIVE = r"""
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

constexpr int NN=12, RR=8, INF=80000000, LEAF=6;
using U=uint32_t;
int n,m,aa,bb,gg,hh,DM;
int home[2], goal[2], cap[2], p[RR], d[RR], q[RR];
int tt[NN][NN], cc[NN][NN], red[RR][NN][NN];
int potential[RR][NN], constantCost, required, mandatory, full;
int destDemand[NN], limitMask;
bool fastCapacity;
atomic<int> incumbent;
mutex outputLock;
string resultFile;
vector<pair<vector<int>,vector<int>>> seeds;

inline int bit(int i){return 1<<i;}
inline int pop(int x){return __builtin_popcount((unsigned)x);}
inline int low(int x){return __builtin_ctz((unsigned)x);}

struct Feature {
    int base;
    int first[RR], last[RR], direct[RR];
    uint16_t fm[RR], lm[RR];
};
struct Route {
    Feature f;
    uint8_t sz;
    int8_t at[NN], pos[NN];
    uint16_t nominal[NN];
    int meter[NN];
    int mask;
};
struct Node {
    Feature f;
    int lo, hi, left=-1, right=-1;
};
struct Group {
    vector<Route> routes;
    vector<Node> tree;
};
vector<Group> pool[2];

inline int reduced(const Route &x,int r,int i,int j){
    return 2*gg*q[r]*(x.meter[j]-x.meter[i])
         + potential[r][x.at[j]]-potential[r][x.at[i]];
}

bool makeRoute(int k,const vector<int>& path,Route &x){
    x.sz=path.size();
    x.mask=0;
    for(int i=0;i<n;++i) x.pos[i]=-1;
    for(int l=0;l<x.sz;++l){
        int i=path[l];
        if(x.mask&bit(i)) return false;
        x.at[l]=i; x.pos[i]=l; x.mask|=bit(i);
        if(l){
            int j=path[l-1];
            if(!tt[j][i]) return false;
            x.nominal[l]=x.nominal[l-1]+tt[j][i];
            x.meter[l]=x.meter[l-1]+cc[j][i];
        }else x.nominal[l]=x.meter[l]=0;
    }
    if((x.mask&mandatory)!=mandatory) return false;
    x.f.base=2*aa*x.meter[x.sz-1];
    for(int r=0;r<m;++r){
        int i=x.pos[p[r]], j=x.pos[d[r]];
        x.f.first[r]=x.f.last[r]=x.f.direct[r]=INF;
        x.f.fm[r]=x.f.lm[r]=0;
        if(i>=0 && i<j && j<x.sz-1)
            x.f.direct[r]=reduced(x,r,i,j)+2*bb*q[r]*x.nominal[i];
        if(i>=0){
            for(int l=i+1;l<x.sz-1 && l!=j;++l)
                x.f.fm[r]|=bit(x.at[l]);
            if(x.f.fm[r]) x.f.first[r]=red[r][x.at[i]][x.at[i+1]]
                                       +2*bb*q[r]*x.nominal[i];
        }
        if(j>0 && j<x.sz-1){
            for(int l=j-1;l>=0 && l!=i;--l) x.f.lm[r]|=bit(x.at[l]);
            if(x.f.lm[r]) x.f.last[r]=red[r][x.at[j-1]][x.at[j]];
        }
    }
    return true;
}

// The path costs are expressed as a fixed shortest-path cost and nonnegative
// reduced arc costs. Charge at least the initial and final pieces of a trip,
// or its complete cost when it is ridden without a transfer.
inline int lower(const Feature &x,const Feature &y,int common,int cutoff){
    int z=x.base+y.base+constantCost;
    if(z>=cutoff) return z;
    int load[NN][2]={}, count[NN]={};
    int reg[NN][RR], who[NN][RR], qty[NN][RR];
    for(int r=0;r<m;++r){
        int a=x.direct[r], b=y.direct[r];
        int f=min((x.fm[r]&common)?x.first[r]:INF,
                  (y.fm[r]&common)?y.first[r]:INF);
        if(f<INF){
            if(x.lm[r]&common) a=min(a,f+x.last[r]);
            if(y.lm[r]&common) b=min(b,f+y.last[r]);
        }
        int v=min(a,b);
        if(v>=INF) return INF;
        z+=v;
        if(z>=cutoff) return z;
        int j=d[r];
        if(destDemand[j]>min(cap[0],cap[1])){
            int k=(a>b), u=count[j]++;
            load[j][k]+=q[r];
            reg[j][u]=abs(a-b);
            who[j][u]=k;
            qty[j][u]=q[r];
        }
    }
    for(int dm=limitMask;dm;dm&=dm-1){
        int j=low(dm);
        for(int k=0;k<2;++k){
            int excess=load[j][k]-cap[k];
            if(excess<=0) continue;
            if(fastCapacity){
                int v1=INF,v2=INF,v3=INF;
                for(int i=0;i<count[j];++i) if(who[j][i]==k){
                    int v=reg[j][i];
                    if(v<v1){v3=v2;v2=v1;v1=v;}
                    else if(v<v2){v3=v2;v2=v;}
                    else if(v<v3) v3=v;
                }
                z+=v1;
                if(excess>1) z+=v2;
                if(excess>2) z+=v3;
                if(excess>3) return INF;
            }else{
                // A fractional relaxation suffices for the generic bound.
                int rate=INF;
                for(int i=0;i<count[j];++i) if(who[j][i]==k)
                    rate=min(rate,reg[j][i]/qty[j][i]);
                z+=rate*excess;
            }
            if(z>=cutoff) return z;
        }
    }
    return z;
}

inline void unionFeature(Feature &a,const Feature &b){
    a.base=min(a.base,b.base);
    for(int r=0;r<m;++r){
        a.first[r]=min(a.first[r],b.first[r]);
        a.last[r]=min(a.last[r],b.last[r]);
        a.direct[r]=min(a.direct[r],b.direct[r]);
        a.fm[r]|=b.fm[r]; a.lm[r]|=b.lm[r];
    }
}
inline int key(const Route &x,int j){
    if(!j) return x.f.base;
    --j;
    int r=j/3;
    if(j%3==0) return min(90000,min(x.f.first[r],x.f.direct[r]));
    if(j%3==1) return min(50000,x.f.last[r]);
    return min(100000,x.f.direct[r]);
}

int build(Group &g,int lo,int hi){
    int v=g.tree.size();
    g.tree.emplace_back();
    g.tree[v].lo=lo;g.tree[v].hi=hi;
    if(hi-lo<=LEAF){
        Feature f=g.routes[lo].f;
        for(int i=lo+1;i<hi;++i) unionFeature(f,g.routes[i].f);
        g.tree[v].f=f;
    }else{
        int axis=0, score=-1;
        for(int j=0;j<=3*m;++j){
            int a=INF,b=-1,small2=INF,big2=-1;
            for(int u=0;u<11;++u){
                int z=key(g.routes[lo+(hi-lo-1)*u/10],j);
                if(z<a){small2=a;a=z;}else small2=min(small2,z);
                if(z>b){big2=b;b=z;}else big2=max(big2,z);
            }
            int range=(b-a)+(big2-small2);
            int w=!j?9:((j-1)%3==0?5:((j-1)%3==1?4:2));
            if(range*w>score){axis=j;score=range*w;}
        }
        int mid=(lo+hi)/2;
        nth_element(g.routes.begin()+lo,g.routes.begin()+mid,g.routes.begin()+hi,
                    [axis](const Route &x,const Route &y){return key(x,axis)<key(y,axis);});
        int l=build(g,lo,mid), r=build(g,mid,hi);
        g.tree[v].left=l;g.tree[v].right=r;
        g.tree[v].f=g.tree[l].f;
        unionFeature(g.tree[v].f,g.tree[r].f);
    }
    return v;
}

struct Option {
    U arcs;
    int hubs, k, lb;
};
struct Schedule {
    int stamp=0;
    bool ok=false;
    int delay=0;
    int a[2][NN];
};

struct Worker {
    const Route *rt[2];
    vector<Option> opts[RR];
    int order[RR], suffix[RR+1];
    Option chosen[RR];
    vector<Schedule> times;
    int epoch=0;
    int result, fixed, hubsPossible;
    bool exact;
    int load[2*NN]={};

    Worker():times(1<<n){}

    // Every departure from an earlier active hub follows its meeting.
    // Grow a superset of the hubs that can occur, in meeting-time order.
    int possible(int common) {
        int before[2][NN];
        for(int k=0;k<2;++k){
            int b=0;
            for(int l=0;l<rt[k]->sz;++l){
                int i=rt[k]->at[l];
                before[k][i]=b;
                b|=bit(i);
            }
        }
        int allow=0, rest=common;
        while(rest){
            int old=allow;
            for(int u=rest;u;u&=u-1){
                int i=low(u);
                int t0=rt[0]->nominal[rt[0]->pos[i]];
                int t1=rt[1]->nominal[rt[1]->pos[i]];
                if(t0-t1<=DM*(1+pop(allow&before[1][i])) &&
                   t1-t0<=DM*(1+pop(allow&before[0][i]))){
                    allow|=bit(i);
                    rest^=bit(i);
                }
            }
            if(old==allow) break;
        }
        return allow;
    }

    Feature refined(const Route &x,int common){
        Feature f=x.f;
        for(int r=0;r<m;++r){
            int i=x.pos[p[r]],j=x.pos[d[r]];
            int u=f.fm[r]&common;
            if(u){
                int l=NN;
                for(;u;u&=u-1) l=min(l,(int)x.pos[low(u)]);
                f.first[r]=reduced(x,r,i,l)+2*bb*q[r]*x.nominal[i];
            }
            u=f.lm[r]&common;
            if(u){
                int l=-1;
                for(;u;u&=u-1) l=max(l,(int)x.pos[low(u)]);
                f.last[r]=reduced(x,r,l,j);
            }
        }
        return f;
    }

    Schedule& calendar(int hubs){
        Schedule &s=times[hubs];
        if(s.stamp==epoch) return s;
        s.stamp=epoch;s.ok=false;s.delay=0;
        for(int k=0;k<2;++k){
            for(int l=0;l<rt[k]->sz;++l) s.a[k][l]=rt[k]->nominal[l];
        }
        if(hubs){
            struct Bound{int k,u,l,v,w;};
            Bound edges[6*NN];
            int ne=0;
            for(int k=0;k<2;++k){
                const Route &x=*rt[k];
                for(int l=0;l+1<x.sz;++l){
                    int i=x.at[l], j=x.at[l+1], w=tt[i][j];
                    bool h=hubs&bit(i);
                    edges[ne++]={k,l,k,l+1,w};
                    edges[ne++]={k,l+1,k,l,-w-(h?DM:0)};
                    if(h) edges[ne++]={1-k,rt[1-k]->pos[i],k,l+1,w};
                }
            }
            bool stable=false;
            for(int pass=0;pass<=rt[0]->sz+rt[1]->sz;++pass){
                bool moved=false;
                for(int j=0;j<ne;++j){
                    auto b=edges[j];
                    int z=s.a[b.k][b.u]+b.w;
                    if(z>s.a[b.l][b.v]){
                        if(b.v==0) return s;
                        s.a[b.l][b.v]=z;
                        moved=true;
                    }
                }
                if(!moved){stable=true;break;}
            }
            if(!stable) return s;
            for(int k=0;k<2;++k){
                int e=rt[k]->sz-1;
                s.delay+=s.a[k][e]-rt[k]->nominal[e];
            }
        }
        s.ok=true;return s;
    }

    void save(int z,const Schedule &s){
        if(z>=incumbent.load(memory_order_relaxed)) return;
        lock_guard<mutex> lock(outputLock);
        if(z>=incumbent.load(memory_order_relaxed)) return;
        string tmp=resultFile+".part";
        ofstream out(tmp);
        if(!out) return;
        out<<z<<"\n";
        for(int k=0;k<2;++k){
            const Route &x=*rt[k];
            out<<(int)x.sz<<"\n";
            for(int l=0;l<x.sz;++l){
                int w= l+1==x.sz ? 0 : s.a[k][l+1]-s.a[k][l]-tt[x.at[l]][x.at[l+1]];
                out<<(int)x.at[l]<<" "<<s.a[k][l]<<" "<<w<<"\n";
            }
        }
        for(int r=0;r<m;++r){
            const Option &o=chosen[r];
            out<<__builtin_popcount(o.arcs);
            int i=p[r];
            while(i!=d[r]){
                bool found=false;
                for(int k=0;k<2;++k){
                    int l=rt[k]->pos[i];
                    if(l>=0 && (o.arcs&(U(1)<<(k*NN+l)))){
                        int j=rt[k]->at[l+1];
                        out<<" "<<i<<" "<<k<<" "<<j;
                        i=j;found=true;break;
                    }
                }
                if(!found) return;
            }
            out<<"\n";
        }
        out.close();
        if(out && rename(tmp.c_str(),resultFile.c_str())==0)
            incumbent.store(z,memory_order_relaxed);
    }

    void paths(int r,int k,int l,U arcs,int seen,int hubs,int z,int start){
        const Route &x=*rt[k];
        if(l+1>=x.sz-1) return;
        int i=x.at[l],j=x.at[l+1], b=bit(j);
        if(seen&b) return;
        z+=red[r][i][j];
        if(fixed+z>=result) return;
        arcs|=U(1)<<(k*NN+l);
        if(j==d[r]){
            opts[r].push_back({arcs,hubs,start,z});
            return;
        }
        paths(r,k,l+1,arcs,seen|b,hubs,z,start);
        if((hubsPossible&b) && q[r]<=cap[1-k])
            paths(r,1-k,rt[1-k]->pos[j],arcs,seen|b,hubs|b,z,start);
    }

    void assign(int l,int z,int hubs,U one,U two,U three){
        if(exact) result=min(result,incumbent.load(memory_order_relaxed));
        if(z+suffix[l]>=result) return;
        if(l==m){
            Schedule &s=calendar(hubs);
            if(!s.ok) return;
            z+=2*hh*s.delay;
            for(int r=0;r<m;++r){
                int k=chosen[r].k,i=rt[k]->pos[p[r]];
                z+=2*bb*q[r]*(s.a[k][i]-rt[k]->nominal[i]);
            }
            if(z<result){
                result=z;
                save(z,s);
            }
            return;
        }
        int r=order[l];
        for(const Option &o:opts[r]){
            if(z+o.lb+suffix[l+1]>=result) break;
            if(fastCapacity){
                if(o.arcs&three) continue;
                chosen[r]=o;
                assign(l+1,z+o.lb,hubs|o.hubs,one|o.arcs,two|(one&o.arcs),three|(two&o.arcs));
            }else{
                U b=o.arcs;
                for(;b;b&=b-1){
                    int i=low(b);
                    if(load[i]+q[r]>cap[i/NN]) break;
                }
                if(b) continue;
                for(b=o.arcs;b;b&=b-1) load[low(b)]+=q[r];
                chosen[r]=o;
                assign(l+1,z+o.lb,hubs|o.hubs,0,0,0);
                for(b=o.arcs;b;b&=b-1) load[low(b)]-=q[r];
            }
        }
    }

    int evaluate(const Route &x,const Route &y,int cut,bool exhaustive){
        exact=exhaustive;
        int common=x.mask&y.mask&~(bit(goal[0])|bit(goal[1]));
        if(((x.mask|y.mask)&required)!=required) return INF;
        if(lower(x.f,y.f,common,cut)>=cut) return INF;
        rt[0]=&x;rt[1]=&y;
        hubsPossible=possible(common);
        Feature f=refined(x,hubsPossible),g=refined(y,hubsPossible);
        if(lower(f,g,hubsPossible,cut)>=cut) return INF;

        fixed=x.f.base+y.f.base+constantCost;
        result=cut;
        int minSum=0;
        for(int r=0;r<m;++r){
            opts[r].clear();
            for(int k=0;k<2;++k){
                int i=rt[k]->pos[p[r]];
                if(i>=0 && q[r]<=cap[k])
                    paths(r,k,i,0,bit(p[r]),0,2*bb*q[r]*rt[k]->nominal[i],k);
            }
            if(opts[r].empty()) return INF;
            sort(opts[r].begin(),opts[r].end(),[](const Option &a,const Option &b){
                if(a.lb!=b.lb) return a.lb<b.lb;
                if(a.hubs!=b.hubs) return a.hubs<b.hubs;
                return a.arcs<b.arcs;
            });
            minSum+=opts[r][0].lb;
            if(fixed+minSum>=cut) return INF;
            order[r]=r;
        }
        sort(order,order+m,[this](int a,int b){return opts[a].size()<opts[b].size();});
        suffix[m]=0;
        for(int l=m-1;l>=0;--l) suffix[l]=suffix[l+1]+opts[order[l]][0].lb;
        ++epoch;
        // Exact calls do not use the return value (the incumbent may improve
        // asynchronously). Local search returns the value of this route pair.
        assign(0,fixed,0,0,0,0);
        return result<cut ? result:INF;
    }

    void search(const Group &g,const Group &h,int v,int w,int common,int bound){
        int cut=incumbent.load(memory_order_relaxed);
        if(bound>=cut) return;
        const Node &a=g.tree[v], &b=h.tree[w];
        if(a.left<0 && b.left<0){
            for(int i=a.lo;i<a.hi;++i){
                const Route &x=g.routes[i];
                cut=incumbent.load(memory_order_relaxed);
                if(lower(x.f,b.f,common,cut)>=cut) continue;
                for(int j=b.lo;j<b.hi;++j)
                    evaluate(x,h.routes[j],incumbent.load(memory_order_relaxed),true);
            }
        }else{
            bool split=b.left<0 || (a.left>=0 && a.hi-a.lo>=b.hi-b.lo);
            int v0=split?a.left:v, v1=split?a.right:v;
            int w0=split?w:b.left, w1=split?w:b.right;
            int b0=lower(g.tree[v0].f,h.tree[w0].f,common,cut);
            int b1=lower(g.tree[v1].f,h.tree[w1].f,common,cut);
            if(b0<=b1){
                search(g,h,v0,w0,common,b0);
                search(g,h,v1,w1,common,b1);
            }else{
                search(g,h,v1,w1,common,b1);
                search(g,h,v0,w0,common,b0);
            }
        }
    }
};

using Paths=pair<vector<int>,vector<int>>;
struct Candidate{
    int value;
    Paths pair;
    bool operator<(const Candidate &b) const{return value<b.value;}
};

uint64_t encode(const vector<int> &x){
    uint64_t u=0;
    for(int i:x) u=(u<<4)|(i+1);
    return u;
}

void localSearch(){
    Worker work;
    vector<Candidate> beam;
    unordered_set<string> seen;
    auto attempt=[&](const Paths &p, vector<Candidate>& next){
        uint64_t u=encode(p.first), v=encode(p.second);
        string key((const char*)&u,sizeof(u));
        key.append((const char*)&v,sizeof(v));
        if(!seen.insert(key).second) return;
        Route a,b;
        if(!makeRoute(0,p.first,a) || !makeRoute(1,p.second,b)) return;
        int best=incumbent.load(memory_order_relaxed);
        int cut=best+best/14+2;
        int z=work.evaluate(a,b,cut,false);
        if(z<cut) next.push_back({z,p});
    };
    for(const Paths &p:seeds) attempt(p,beam);
    for(int it=0;it<12 && !beam.empty();++it){
        sort(beam.begin(),beam.end());
        if(beam.size()>22) beam.resize(22);
        vector<Candidate> next;
        for(const auto &s:beam) for(int k=0;k<2;++k){
            const vector<int>& old=(k?s.pair.second:s.pair.first);
            int mask=0;
            for(int i:old) mask|=bit(i);
            auto trial=[&](const vector<int>& x){
                if(k) attempt({s.pair.first,x},next);
                else attempt({x,s.pair.second},next);
            };
            int len=old.size();
            for(int l=1;l<len;++l){
                for(int u=full^mask;u;u&=u-1){
                    auto x=old;
                    x.insert(x.begin()+l,low(u));
                    trial(x);
                    if(l<len-1 && !(mandatory&bit(old[l]))){
                        x=old;x[l]=low(u);trial(x);
                    }
                }
                if(l==len-1) continue;
                auto x=old;
                x.erase(x.begin()+l);
                if(!(mandatory&bit(old[l]))) trial(x);
                for(int j=1;j<(int)x.size();++j) if(j!=l){
                    auto y=x;y.insert(y.begin()+j,old[l]);trial(y);
                }
                for(int j=l+1;j<len-1;++j){
                    auto y=old;swap(y[l],y[j]);trial(y);
                    if(j-l>1){y=old;reverse(y.begin()+l,y.begin()+j+1);trial(y);}
                }
            }
        }
        beam.swap(next);
    }
}

int remaining[2][1<<NN][NN];
int tail(int k,int mask,int i){
    int &x=remaining[k][mask][i];
    if(x>=0) return x;
    if(!mask) return x= (tt[i][goal[k]] ? 2*aa*cc[i][goal[k]] : INF);
    // This routine is used on shortest-path distances, computed below.
    return x=INF;
}
int cm[NN][NN];
int requiredTail(int k,int mask,int i){
    int &x=remaining[k][mask][i];
    if(x>=0) return x;
    if(!mask) return x=2*aa*cm[i][goal[k]];
    x=INF;
    for(int u=mask;u;u&=u-1){
        int j=low(u);
        x=min(x,2*aa*cm[i][j]+requiredTail(k,mask^bit(j),j));
    }
    return x;
}

void enumerate(int k,vector<int> &path,int mask,int cost,int cutoff){
    int i=path.back(), missing=mandatory&~mask;
    if(cost+requiredTail(k,missing,i)>=cutoff) return;
    int e=goal[k];
    if(!missing && tt[i][e] && cost+2*aa*cc[i][e]<cutoff){
        path.push_back(e);
        Route x;
        if(makeRoute(k,path,x)) pool[k][x.mask].routes.push_back(x);
        path.pop_back();
    }
    for(int u=full&~(mask|bit(e));u;u&=u-1){
        int j=low(u);
        if(!tt[i][j]) continue;
        path.push_back(j);
        enumerate(k,path,mask|bit(j),cost+2*aa*cc[i][j],cutoff);
        path.pop_back();
    }
}

struct Task {
    int a,b,v,w,common,bound;
};
vector<Task> tasks;

void makeTasks(int a,int b,int v,int w,int common,int cut){
    const Node &x=pool[0][a].tree[v], &y=pool[1][b].tree[w];
    int lb=lower(x.f,y.f,common,cut);
    if(lb>=cut) return;
    if((int64_t)(x.hi-x.lo)*(y.hi-y.lo)<=6000000){
        tasks.push_back({a,b,v,w,common,lb});
    }else if(y.left<0 || (x.left>=0 && x.hi-x.lo>=y.hi-y.lo)){
        makeTasks(a,b,x.left,w,common,cut);
        makeTasks(a,b,x.right,w,common,cut);
    }else{
        makeTasks(a,b,v,y.left,common,cut);
        makeTasks(a,b,v,y.right,common,cut);
    }
}

int main(int argc,char **argv){
    if(argc!=3) return 1;
    resultFile=argv[2];
    ifstream in(argv[1]);
    int first, ns;
    in>>n>>m>>aa>>bb>>gg>>hh>>DM;
    if(n>NN || m>RR || n<2 || m<1) return 1;
    full=(1<<n)-1;
    fastCapacity=true;
    for(int k=0;k<2;++k){
        in>>home[k]>>goal[k]>>cap[k];
        fastCapacity&=cap[k]==3;
    }
    for(int r=0;r<m;++r){
        in>>p[r]>>d[r]>>q[r];
        required|=bit(p[r])|bit(d[r]);
        destDemand[d[r]]+=q[r];
        fastCapacity&=q[r]==1;
    }
    for(int i=0;i<n;++i){
        if(destDemand[i]>max(cap[0],cap[1])) mandatory|=bit(i);
        if(destDemand[i]>min(cap[0],cap[1])) limitMask|=bit(i);
    }
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) in>>tt[i][j];
    for(int i=0;i<n;++i) for(int j=0;j<n;++j){
        in>>cc[i][j];
        cm[i][j]=i==j?0:(tt[i][j]?cc[i][j]:INF/100);
    }
    in>>first>>ns;
    incumbent.store(first);
    for(int j=0;j<ns;++j){
        Paths s;
        for(int k=0;k<2;++k){
            int len;in>>len;
            auto &v=k?s.second:s.first;
            v.resize(len);
            for(int &a:v) in>>a;
        }
        seeds.push_back(move(s));
    }
    for(int k=0;k<n;++k) for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        cm[i][j]=min(cm[i][j],cm[i][k]+cm[k][j]);
    for(int r=0;r<m;++r){
        int w=gg*q[r];
        constantCost+=2*w*cm[p[r]][d[r]];
        for(int i=0;i<n;++i) potential[r][i]=w*(cm[i][d[r]]-cm[p[r]][i]);
        for(int i=0;i<n;++i) for(int j=0;j<n;++j)
            red[r][i][j]=2*w*cc[i][j]+potential[r][j]-potential[r][i];
    }
    localSearch();

    for(int k=0;k<2;++k)
        for(int b=0;b<(1<<n);++b)
            fill(remaining[k][b],remaining[k][b]+n,-1);

    auto generate=[&](int k){
        pool[k].resize(1<<n);
        vector<int> path={home[k]};
        int other=requiredTail(1-k,mandatory&~bit(home[1-k]),home[1-k]);
        int cut=incumbent.load()-constantCost-other;
        enumerate(k,path,bit(home[k]),0,cut);
        for(auto &g:pool[k]) if(!g.routes.empty()){
            g.tree.reserve(g.routes.size()/2+1);
            build(g,0,g.routes.size());
        }
    };
    // The two tail tables are independent, but each generator needs the
    // other table's root. Finish those calls before starting the threads.
    for(int k=0;k<2;++k)
        requiredTail(k,mandatory&~bit(home[k]),home[k]);
    thread gen(generate,1);
    generate(0);
    gen.join();

    int cut=incumbent.load();
    vector<int> masks[2];
    for(int k=0;k<2;++k) for(int a=0;a<=full;++a)
        if(!pool[k][a].tree.empty()) masks[k].push_back(a);
    for(int a:masks[0]) for(int b:masks[1]){
        if(((a|b)&required)!=required) continue;
        int common=a&b&~(bit(goal[0])|bit(goal[1]));
        makeTasks(a,b,0,0,common,cut);
    }
    sort(tasks.begin(),tasks.end(),[](const Task &a,const Task &b){return a.bound<b.bound;});
    atomic<size_t> index{0};
    auto run=[&](){
        Worker worker;
        for(;;){
            size_t i=index.fetch_add(1,memory_order_relaxed);
            if(i>=tasks.size()) break;
            const Task &t=tasks[i];
            if(t.bound>=incumbent.load(memory_order_relaxed)) break;
            worker.search(pool[0][t.a],pool[1][t.b],t.v,t.w,t.common,t.bound);
        }
    };
    thread other(run);
    run();
    other.join();
}
"""


def main():
    start = time.monotonic()
    budget = int(os.environ["ORTOPIA_SECONDS_LEFT"])
    deadline = start + budget
    for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[var] = "2"

    with open(sys.argv[1], encoding="utf-8") as f:
        data = json.load(f)
    outpath = sys.argv[2]
    net = data["network"]
    ids = [v["id"] for v in net["nodes"]]
    idx = {j: i for i, j in enumerate(ids)}
    n = len(ids)
    req = data["requests"]
    vehicles = data["vehicles"]
    m = len(req)
    t, c = net["t_ij"], net["c_ij"]
    p = [idx[r["p_r"]] for r in req]
    d = [idx[r["d_r"]] for r in req]
    q = [r["q_r"] for r in req]
    s = [idx[v["O_k"]] for v in vehicles]
    e = [idx[v["D_k"]] for v in vehicles]
    cap = [v["u_k"] for v in vehicles]
    pars = data["parameters"]
    alpha, beta, theta, delta = (pars[k] for k in ("alpha", "beta", "theta", "delta"))
    dm, big = pars["d_max"], pars["M"]
    bits = [1 << i for i in range(n)]
    record = math.inf

    def publish(routes, paths, A, D):
        nonlocal record
        score = 0
        road_sets = []
        loads = {}
        for k, rt in enumerate(routes):
            if len(set(rt)) != len(rt) or rt[0] != s[k] or rt[-1] != e[k] or A[k][s[k]]:
                return
            if any(not 0 <= w <= dm for w in D[k]) or any(not 0 <= a <= big for a in A[k]):
                return
            edges = set(zip(rt, rt[1:]))
            road_sets.append(edges)
            for i, j in edges:
                if not t[i][j] or A[k][j] != A[k][i] + D[k][i] + t[i][j]:
                    return
                score += alpha * c[i][j]
            score += delta * sum(D[k])
        request_times, transfers, arcs = {}, {}, {}
        waiting_allowed = set()
        for r, path in enumerate(paths):
            key = str(req[r]["id"])
            if not path or path[0][0] != p[r] or path[-1][2] != d[r]:
                return
            cur = A[path[0][1]][p[r]]
            score += beta * q[r] * cur
            rt = [0] * n
            rt[p[r]] = cur
            last, node = path[0][1], p[r]
            seen = {node}
            transfers[key] = []
            for i, k, j in path:
                if i != node or j in seen or j == e[k] or (i, j) not in road_sets[k]:
                    return
                seen.add(j)
                node = j
                loads[i, k, j] = loads.get((i, k, j), 0) + q[r]
                if loads[i, k, j] > cap[k]:
                    return
                if k != last:
                    if A[last][i] > A[k][i] + D[k][i] or A[k][i] > A[last][i] + D[last][i]:
                        return
                    waiting_allowed.update(((k, i), (last, i)))
                    transfers[key].append({"node": ids[i], "from_vehicle": last, "to_vehicle": k})
                last = k
                cur += t[i][j]
                rt[j] = cur
                score += theta * q[r] * c[i][j]
            if any(t[i][j] and rt[i] + t[i][j] > rt[j] + big for i in range(n) for j in range(n)):
                return
            request_times[key] = dict(zip(ids, rt))
            arcs[key] = [[ids[i], k, ids[j]] for i, k, j in path]
        if any(w and (k, i) not in waiting_allowed for k, row in enumerate(D) for i, w in enumerate(row)):
            return
        if score >= record:
            return
        record = score
        ans = {
            "problem_id": "P0112",
            "schema_version": "benchmark.template.v1",
            "instance_sha256": "f9666b17c26075a50c556921cb01c1c7f6e526a7b98300d951e2a741aeea1e73",
            "objective": score,
            "decisions": {
                "vehicle_routes": {str(k): [ids[i] for i in rt] for k, rt in enumerate(routes)},
                "passenger_arcs": arcs,
                "arrival_times": {str(k): dict(zip(ids, row)) for k, row in enumerate(A)},
                "dwell_times": {str(k): dict(zip(ids, row)) for k, row in enumerate(D)},
                "transfers": transfers,
                "request_times": request_times,
            },
        }
        with open(outpath + ".tmp", "w", encoding="utf-8") as f:
            json.dump(ans, f, separators=(",", ":"), allow_nan=False)
        os.replace(outpath + ".tmp", outpath)

    def no_transfer_times(routes):
        A = [[0] * n for _ in vehicles]
        for k, rt in enumerate(routes):
            for i, j in zip(rt, rt[1:]):
                A[k][j] = A[k][i] + t[i][j]
        return A, [[0] * n for _ in vehicles]

    def solo(k, sub):
        rr = [r for r in range(m) if sub & (1 << r)]
        origin, end = s[k], e[k]
        if any(p[r] == end or d[r] in (origin, end) for r in rr):
            return math.inf, ()
        need = 0
        for r in rr:
            need |= bits[p[r]] | bits[d[r]]
        full = 1 << n
        tab = [None] * full
        ini = bits[origin]
        tab[ini] = {origin: 0}
        prev = {}
        best, finish = math.inf, None
        for mask in range(ini, full):
            states = tab[mask]
            if not states:
                continue
            remaining = onboard = forbidden = 0
            for r in rr:
                if not mask & bits[p[r]]:
                    remaining += q[r]
                    forbidden |= bits[d[r]]
                elif not mask & bits[d[r]]:
                    onboard += q[r]
            if onboard > cap[k]:
                continue
            if mask & need == need:
                for i, val in states.items():
                    if t[i][end] and val + alpha * c[i][end] < best:
                        best, finish = val + alpha * c[i][end], (mask, i)
            more = (full - 1) & ~(mask | forbidden | bits[end])
            pc = alpha + theta * onboard
            wc = beta * remaining
            while more:
                b = more & -more
                more ^= b
                j = b.bit_length() - 1
                newmask = mask | b
                dest = tab[newmask]
                if dest is None:
                    dest = tab[newmask] = {}
                val0 = dest.get(j, math.inf)
                for i, val in states.items():
                    if t[i][j]:
                        z = val + pc * c[i][j] + wc * t[i][j]
                        if z < val0:
                            val0 = z
                            dest[j] = z
                            prev[newmask, j] = (mask, i)
        if finish is None:
            return math.inf, ()
        rt = [end]
        while finish is not None:
            rt.append(finish[1])
            finish = prev.get(finish)
        return best, tuple(reversed(rt))

    # First save a feasible incumbent, independently of the native search.
    all_sub = (1 << m) - 1
    car = [[None] * (all_sub + 1) for _ in vehicles]
    seeds = []
    sub_order = sorted(range(all_sub + 1), key=lambda x: abs(2 * x.bit_count() - m))
    for sub in sub_order:
        other = all_sub ^ sub
        z0, r0 = solo(0, sub)
        z1, r1 = solo(1, other)
        car[0][sub], car[1][other] = (z0, r0), (z1, r1)
        if r0 and r1:
            routes = (r0, r1)
            seeds.append((z0 + z1, routes))
            if z0 + z1 < record:
                paths = []
                for r in range(m):
                    k = 0 if sub & (1 << r) else 1
                    rt = routes[k]
                    part = rt[rt.index(p[r]):rt.index(d[r]) + 1]
                    paths.append([(i, k, j) for i, j in zip(part, part[1:])])
                publish(routes, paths, *no_transfer_times(routes))
        if math.isfinite(record) and time.monotonic() > deadline - 9:
            break

    if time.monotonic() > deadline - 9 or not math.isfinite(record):
        return
    if n > 12 or m > 8 or len(vehicles) != 2:
        return
    if any(int(z) != z for z in (alpha, beta, theta, delta, dm, record)):
        return

    compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    if not compiler:
        return
    with tempfile.TemporaryDirectory(prefix="transfer_search_") as folder:
        source, binary, infile, outfile = (os.path.join(folder, x) for x in ("core.cpp", "core", "input", "best"))
        with open(source, "w", encoding="utf-8") as f:
            f.write(NATIVE)
        with open(infile, "w", encoding="utf-8") as f:
            def row(seq):
                f.write(" ".join(str(int(x)) for x in seq) + "\n")
            row((n, m, alpha, beta, theta, delta, dm))
            for k in range(2):
                row((s[k], e[k], cap[k]))
            for r in range(m):
                row((p[r], d[r], q[r]))
            for a in itertools.chain(t, c):
                row(a)
            seed_routes = [a for _, a in sorted(seeds)[:28]]
            row((2 * record, len(seed_routes)))
            for rt in seed_routes:
                for v in rt:
                    row((len(v), *v))
        try:
            cs = subprocess.run(
                [compiler, "-std=c++17", "-O3", "-march=native", "-pthread", source, "-o", binary],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                timeout=max(1, min(60, deadline - time.monotonic() - 7)),
            )
            if cs.returncode:
                return
        except (OSError, subprocess.TimeoutExpired):
            return

        read_mtime = None

        def import_result():
            nonlocal read_mtime
            try:
                tm = os.stat(outfile).st_mtime_ns
                if tm == read_mtime:
                    return
                with open(outfile, encoding="ascii") as f:
                    v = iter(map(int, f.read().split()))
                    next(v)
                    A, D = [[0] * n for _ in vehicles], [[0] * n for _ in vehicles]
                    routes = [[], []]
                    for k in range(2):
                        for _ in range(next(v)):
                            i, a, w = next(v), next(v), next(v)
                            routes[k].append(i)
                            A[k][i], D[k][i] = a, w
                    paths = [
                        [(next(v), next(v), next(v)) for _ in range(next(v))]
                        for _ in req
                    ]
                publish(routes, paths, A, D)
                read_mtime = tm
            except (OSError, ValueError, IndexError, StopIteration):
                pass

        if time.monotonic() > deadline - 6:
            return
        try:
            proc = subprocess.Popen(
                [binary, infile, outfile], 
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
        except OSError:
            return
        try:
            while proc.poll() is None:
                left = deadline - time.monotonic() - 5
                if left <= 0:
                    break
                import_result()
                try:
                    proc.wait(timeout=min(2.0, left))
                except subprocess.TimeoutExpired:
                    pass
        finally:
            if proc.poll() is None:
                proc.kill()
                try:
                    proc.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    pass
            import_result()


if __name__ == "__main__":
    main()
