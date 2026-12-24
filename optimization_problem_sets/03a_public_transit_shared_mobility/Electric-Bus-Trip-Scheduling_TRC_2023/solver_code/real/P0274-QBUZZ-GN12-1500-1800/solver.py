import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
END = START + max(0, SECONDS - min(18, max(2, SECONDS // 20)))
for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[key] = '2'

import hashlib
import heapq
import itertools
import json
import math
import random
import shutil
import subprocess
import tempfile
import warnings
from array import array
from bisect import bisect_right
from collections import defaultdict, deque
from decimal import Decimal

NATIVE = r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>
using namespace std;
using L=long long;
using M=__uint128_t;
const L INF=1LL<<57;
struct O{L e,c;int a;};
struct P{L e,c;int a,p;};
struct Edge{int j; vector<O> o; L low;};
struct Node{int a;M ban;vector<O> in,out;vector<Edge> adj;L low;};
vector<Node> g;
vector<vector<P>> levels;
vector<int> seq,rec;
L cap,steps=0;
int got,quota,maxdepth;
bool stop=false,clipped=false;
chrono::steady_clock::time_point deadline;
void search(int i,int d,M ban){
  if(((++steps)&255)==0 && chrono::steady_clock::now()>=deadline){stop=true;return;}
  auto &cur=levels[d]; auto &v=g[i];
  if(d){
    L best=INF;int p=-1,a=-1;
    for(int k=0;k<(int)cur.size();++k){
      auto &q=cur[k];
      auto it=upper_bound(v.out.begin(),v.out.end(),cap-q.e,[](L e,const O &b){return e<b.e;});
      if(it==v.out.begin())continue;
      --it;
      if(q.c+it->c<best){best=q.c+it->c;p=k;a=it->a;}
    }
    if(p>=0){
      if(got>=quota){clipped=true;return;}
      ++got;
      rec[0]=2*d+3;rec[2*d+3]=a;
      for(int k=d;k>=0;--k){
        auto &q=levels[k][p];rec[2*k+1]=q.a;rec[2*k+2]=seq[k];p=q.p;
      }
      fwrite(rec.data(),sizeof(int),2*d+4,stdout);
    }
  }
  if(d+1>=maxdepth)return;
  for(auto &ed:v.adj){
    const int j=ed.j;
    if((ban>>j&1)||cur.front().e+ed.low>cap)continue;
    auto &next=levels[d+1];next.clear();
    L lim=cap-g[j].low;
    for(int k=0;k<(int)cur.size();++k){
      auto &q=cur[k];
      for(auto &o:ed.o){
        if(q.e+o.e>lim)break;
        next.push_back({q.e+o.e,q.c+o.c,o.a,k});
      }
    }
    if(next.empty())continue;
    sort(next.begin(),next.end(),[](const P&a,const P&b){return a.e<b.e||(a.e==b.e&&a.c<b.c);});
    int m=0;L best=INF;
    for(auto p:next)if(p.c<best){next[m++]=p;best=p.c;}
    next.resize(m);seq[d+1]=g[j].a;
    search(j,d+1,ban|g[j].ban);
    if(stop||clipped)return;
  }
}
int main(int argc,char**argv){
  if(argc!=7)return 4;
  ifstream f(argv[1]);int n;f>>n>>cap;
  g.resize(n);levels.resize(n);seq.resize(n);rec.resize(2*n+2);
  auto read=[&](vector<O>&w){int m;f>>m;w.resize(m);for(auto &x:w)f>>x.e>>x.c>>x.a;};
  for(auto &v:g){
    unsigned long long a,b;int m;f>>v.a>>a>>b;v.ban=(M(b)<<64)|a;
    read(v.in);read(v.out);f>>m;v.adj.resize(m);
    for(auto &x:v.adj){f>>x.j;read(x.o);}
  }
  if(!f)return 4;
  M mask=(M(strtoull(argv[3],nullptr,10))<<64)|strtoull(argv[2],nullptr,10);
  vector<int> roots;
  for(int i=n-1;i>=0;--i){
    auto &v=g[i];v.low=v.out.empty()?INF:v.out.front().e;
    if(!(mask>>i&1)){v.low=INF;continue;}
    for(auto &a:v.adj){a.low=a.o.front().e+g[a.j].low;v.low=min(v.low,a.low);}
    if(!v.in.empty()&&v.in.front().e+v.low<=cap)roots.push_back(i);
  }
  quota=max(1,atoi(argv[4])/max(1,(int)roots.size()));
  maxdepth=atoi(argv[6]);
  deadline=chrono::steady_clock::now()+chrono::milliseconds(atoll(argv[5]));
  bool incomplete=false;
  for(int i:roots){
    if(chrono::steady_clock::now()>=deadline){stop=true;break;}
    auto &v=g[i];auto &x=levels[0];x.clear();
    for(auto a:v.in){if(a.e+v.low>cap)break;x.push_back({a.e,a.c,a.a,-1});}
    clipped=false;got=0;seq[0]=v.a;
    search(i,0,(~mask)|v.ban);
    incomplete|=clipped;
    if(stop)break;
  }
  return stop||incomplete||maxdepth<n?3:0;
}
'''


def solve(work):
    with open(sys.argv[1], 'rb') as f:
        raw = f.read()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw)
    del raw
    m = data['model_data']
    arcs, buses = m['A'], m['K']
    source, sink = m['source'], m['sink']
    cap = int(Decimal(str(m['E_max'])) * 100000)
    names = [a['id'] for a in arcs]
    arcid = {a: i for i, a in enumerate(names)}
    c = [int(a['cost_ticks']) for a in arcs]
    e = [int(a['energy_ticks']) for a in arcs]
    u = [a['from'] for a in arcs]
    v = [a['to'] for a in arcs]
    service = sorted((i for i,a in enumerate(arcs) if a['kind']=='service'),
                     key=lambda i:(arcs[i]['start'],arcs[i]['end'],i))
    si = {a:i for i,a in enumerate(service)}
    n = len(service)
    full = (1<<n)-1
    lo64 = (1<<64)-1
    bit = [1<<i for i in range(n)]
    C1 = [tuple(arcid[a] for a in row) for row in m['C1']]
    C2 = [tuple(arcid[a] for a in row) for row in m['C2']]
    jobs = [tuple(si[a] for a in row) for row in C2]
    upper = [tuple(si[a] for a in row) for row in C1]
    equality = set(map(frozenset,jobs))
    assert equality <= set(map(frozenset,upper))
    extra = sorted({tuple(sorted(row)) for row in upper if frozenset(row) not in equality})
    J = len(jobs)
    fleet = min(J,len(buses))
    assert n<=128 and J<=64
    job = [-1]*n
    for j,row in enumerate(jobs):
        for i in row:
            assert job[i]==-1
            job[i]=j
    assert min(job)>=0
    D = m['D']
    bal = [[0]*len(D) for _ in arcs]
    for j,d in enumerate(D):
        for a in m['A_plus'][d]:
            bal[arcid[a]][j] += 1
        for a in m['A_minus'][d]:
            bal[arcid[a]][j] -= 1
    bal = list(map(tuple,bal))
    zero = (0,)*len(D)

    def add(x,y):
        return tuple(a+b for a,b in zip(x,y))

    def neg(x):
        return tuple(-a for a in x)

    def pareto(opts):
        out = []
        best = math.inf
        for x in sorted(opts):
            if x[1]<best:
                out.append(x)
                best=x[1]
        return out

    dep = [defaultdict(list) for _ in service]
    ret = [defaultdict(list) for _ in service]
    adj = [defaultdict(lambda:defaultdict(list)) for _ in service]
    ent = {u[a]:i for i,a in enumerate(service)}
    ext = {v[a]:i for i,a in enumerate(service)}
    assert len(ent)==len(ext)==n and not ent.keys()&ext.keys()
    idle = min((a for a in range(len(arcs)) if u[a]==source and v[a]==sink and e[a]<=cap and bal[a]==zero),key=c.__getitem__)
    for a,(x,y) in enumerate(zip(u,v)):
        if a in si or (x==source and y==sink):
            continue
        if x==source and y in ent:
            i=ent[y]; r=service[i]
            dep[i][add(bal[a],bal[r])].append((e[a]+e[r],c[a]+c[r],a))
        elif x in ext and y==sink:
            ret[ext[x]][bal[a]].append((e[a],c[a],a))
        elif x in ext and y in ent:
            i,j=ext[x],ent[y]; r=service[j]
            assert i<j
            adj[i][j][add(bal[a],bal[r])].append((e[a]+e[r],c[a]+c[r],a))
        else:
            raise ValueError('Unexpected network connection')
    for i in range(n):
        dep[i]={b:pareto(o) for b,o in dep[i].items()}
        ret[i]={b:pareto(o) for b,o in ret[i].items()}
        adj[i]={j:{b:pareto(o) for b,o in dd.items()} for j,dd in adj[i].items()}
    pot=[next(iter(o),zero) for o in dep]
    redundant=all(all(b==pot[i] for b in dep[i]) and all(b==neg(pot[i]) for b in ret[i]) and
                  all(add(pot[i],b)==pot[j] for j,dd in adj[i].items() for b in dd) for i in range(n))
    offset=[min(c[service[i]] for i in row) for row in jobs]
    base=len(buses)*c[idle]+sum(offset)
    direct=[0]*n
    implication=bit.copy()
    opposite={i:j for g in jobs if len(g)==2 for i,j in (g,g[::-1])}
    for row in upper:
        for i,j in itertools.permutations(row,2):
            direct[i] |= bit[j]
            if j in opposite:
                implication[i] |= bit[opposite[j]]
    for j in range(n):
        for i in range(n):
            if implication[i]&bit[j]:
                implication[i] |= implication[j]
    ban=[0]*n
    allowed=full
    for i,z in enumerate(implication):
        while z:
            b=z&-z; z-=b
            ban[i] |= direct[b.bit_length()-1]
        if ban[i]&implication[i]:
            allowed ^= bit[i]

    best=math.inf
    incumbent=()

    def export(paths):
        nonlocal best,incumbent
        paths=tuple(sorted(map(tuple,paths)))
        if len(paths)>fleet:
            return False
        actual=paths+((idle,),)*(len(buses)-len(paths))
        score=sum(c[a] for p in actual for a in p)
        if score>=best:
            return False
        used=defaultdict(int)
        shifts={}
        for p in actual:
            x,en,b=source,0,zero
            if len(set(p))!=len(p):
                return False
            for a in p:
                if u[a]!=x:
                    return False
                x=v[a]; en+=e[a]; b=add(b,bal[a]); used[a]+=1
                if a in si:
                    shifts[arcs[a]['job']]=arcs[a]['shift']
            if x!=sink or en>cap or b!=zero:
                return False
        if any(sum(used[a] for a in g)>1 for g in C1) or any(sum(used[a] for a in g)<1 for g in C2):
            return False
        ans={'problem_id':data['problem_id'],'instance_sha256':digest,
             'schema_version':'benchmark.solution.v1','objective':-score/100000,
             'objective_ticks':-score,'decisions':{
                 'routes':{b:[names[a] for a in p] for b,p in zip(buses,actual)},
                 'trip_shifts':shifts,'idle_vehicles':buses[len(paths):]}}
        temp=sys.argv[2]+'.tmp'
        with open(temp,'w',encoding='utf-8') as f:
            json.dump(ans,f,ensure_ascii=False,indent=2)
        os.replace(temp,sys.argv[2])
        best,incumbent=score,paths
        return True

    tailopts=[{b:([x[0] for x in o],o) for b,o in dd.items()} for dd in ret]
    initial=[{b:[(en,co,(a,service[i])) for en,co,a in o] for b,o in dd.items()}
             for i,dd in enumerate(dep)]

    def finish(i,labels):
        ans=None
        for b,opts in labels.items():
            tail=tailopts[i].get(neg(b))
            if tail is None:
                continue
            en0,oo=tail
            for en,co,p in opts:
                k=bisect_right(en0,cap-en)-1
                if k>=0 and (ans is None or co+oo[k][1]<ans[0]):
                    ans=co+oo[k][1],p+(oo[k][2],)
        return ans

    singles={i:r[1] for i in range(n) if (r:=finish(i,initial[i])) is not None}
    patterns=[]
    choice=[0]*J
    order=sorted(range(J),key=lambda j:-sum(ban[i].bit_count() for i in jobs[j]))

    def collect(d,mask,banned):
        if d==J:
            p=tuple(choice)
            patterns.append((mask,p))
            if J<=fleet and all(i in singles for i in p):
                export(singles[i] for i in p)
            return
        j=order[d]
        for i in jobs[j]:
            if not banned&bit[i]:
                choice[j]=i
                collect(d+1,mask|bit[i],banned|ban[i])

    collect(0,0,full^allowed)
    if time.monotonic()>=END:
        return

    # Quickly improve the singleton solution by merging routes, keeping its shift pattern.
    def combine(seq):
        labels=initial[seq[0]]
        for i,j in zip(seq,seq[1:]):
            nxt=defaultdict(list)
            for b,p in labels.items():
                for bb,q in adj[i].get(j,{}).items():
                    z=nxt[add(b,bb)]
                    for en,co,path in p:
                        for ee,cc,a in q:
                            z.append((en+ee,co+cc,path+(a,service[j])))
            labels={b:pareto(o) for b,o in nxt.items() if o}
            if not labels:
                return None
        return finish(seq[-1],labels)

    rng=random.Random(274)
    greedy_end=min(END,time.monotonic()+min(4.,max(.1,(END-time.monotonic())*.035)))
    if incumbent:
        incumbent_shift=tuple(si[a] for p in incumbent for a in p[1:-1:2])
        candidates=[incumbent_shift]+[p for _,p in rng.sample(patterns,min(len(patterns),35))]
        for turn,pat in enumerate(candidates):
            if time.monotonic()>greedy_end:
                break
            if any(i not in singles for i in pat):
                continue
            groups=[((i,),sum(c[a] for a in singles[i]),singles[i]) for i in pat]
            while True:
                move=None
                for i,(p,pc,_) in enumerate(groups):
                    for j,(q,qc,_) in enumerate(groups):
                        if i==j or p[-1]>=q[0] or q[0] not in adj[p[-1]]:
                            continue
                        z=combine(p+q)
                        if z is None:
                            continue
                        saving=pc+qc-c[idle]-z[0]
                        key=saving*(1. if turn==0 else rng.uniform(.85,1.15))
                        if saving>0 and (move is None or key>move[0]):
                            move=key,i,j,p+q,z
                if move is None:
                    break
                _,i,j,seq,(co,path)=move
                for a in sorted((i,j),reverse=True):
                    groups.pop(a)
                groups.append((seq,co,path))
            export(p for _,_,p in groups)

    flat=lambda dd:list(itertools.chain.from_iterable(dd.values()))
    exe=None
    compiler=shutil.which('g++') or shutil.which('clang++')
    graph=os.path.join(work,'graph')
    if redundant and compiler and END-time.monotonic()>8:
        src=os.path.join(work,'walk.cc')
        exe0=os.path.join(work,'walk')
        try:
            with open(src,'w') as f:
                f.write(NATIVE)
            p=subprocess.run([compiler,'-O3','-std=c++17',src,'-o',exe0],stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL,timeout=min(12,END-time.monotonic()-2))
            if p.returncode==0:
                def row(dd):
                    q=flat(dd)
                    return ' '.join(map(str,itertools.chain((len(q),),itertools.chain.from_iterable(q))))
                with open(graph,'w') as f:
                    f.write(f'{n} {cap}\n')
                    for i in range(n):
                        f.write(f'{service[i]} {ban[i]&lo64} {ban[i]>>64}\n')
                        f.write(row(dep[i])+'\n'+row(ret[i])+'\n'+str(len(adj[i]))+'\n')
                        for j,dd in sorted(adj[i].items(),key=lambda x:(min(o[1] for o in flat(x[1])),x[0])):
                            f.write(str(j)+' '+row(dd)+'\n')
                exe=exe0
        except (OSError,subprocess.TimeoutExpired):
            pass

    def enumerate_routes(mask,until,limit):
        mask &= allowed
        buf=array('i')
        for i,p in singles.items():
            if mask&bit[i]:
                buf.extend((len(p),*p))
        if exe and until-time.monotonic()>.25:
            path=os.path.join(work,'paths.bin')
            span=until-time.monotonic()
            try:
                with open(path,'wb') as f:
                    r=subprocess.run([exe,graph,str(mask&lo64),str(mask>>64),str(limit),
                                      str(max(10,int((span-.12)*1000))),str(n)],stdout=f,
                                     stderr=subprocess.DEVNULL,timeout=span+.2)
                if r.returncode in (0,3):
                    with open(path,'rb') as f:
                        buf.frombytes(f.read())
                    return buf,r.returncode==0
            except (OSError,ValueError,subprocess.TimeoutExpired):
                pass
        lo=[math.inf]*n
        forward=[[] for _ in service]
        for i in reversed(range(n)):
            if not mask&bit[i]:
                continue
            lo[i]=min((a[0] for a in flat(ret[i])),default=math.inf)
            for j,dd in sorted(adj[i].items()):
                b=min(a[0] for a in flat(dd))+lo[j]
                if math.isfinite(b):
                    lo[i]=min(lo[i],b)
                    forward[i].append((j,b,dd))

        def walk(i,lab,banned,root):
            z=None if root else finish(i,lab)
            yield z[1] if z is not None else None
            low=min(o[0][0] for o in lab.values())
            for j,lb,dd in forward[i]:
                if banned&bit[j] or low+lb>cap:
                    continue
                nxt=defaultdict(list)
                high=cap-lo[j]
                for b,p in lab.items():
                    for bb,q in dd.items():
                        out=nxt[add(b,bb)]
                        for en,co,path in p:
                            for ee,cc,a in q:
                                if en+ee>high:
                                    break
                                out.append((en+ee,co+cc,path+(a,service[j])))
                nxt={b:pareto(o) for b,o in nxt.items() if o}
                if nxt:
                    yield from walk(j,nxt,banned|ban[j],False)

        q=deque()
        for i in range(n):
            if mask&bit[i]:
                lab={b:o for b,o in initial[i].items() if o[0][0]+lo[i]<=cap}
                if lab:
                    q.append(walk(i,lab,ban[i],True))
        got=0
        while q and got<limit and time.monotonic()<until:
            it=q.popleft()
            for _ in range(24):
                p=next(it,False)
                if p is False:
                    break
                if p:
                    buf.extend((len(p),*p)); got+=1
            else:
                q.append(it)
        return buf,not q

    if time.monotonic()>=END:
        return
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, linear_sum_assignment, linprog, milp
    from scipy.sparse import csc_matrix, coo_matrix, eye, hstack, vstack
    warnings.filterwarnings('ignore',message='Unrecognized options detected')
    EPS=0.000002

    def act(until):
        return time.monotonic()<until-.07

    def cutoff():
        return (best-base)/100000.

    def top(x,k):
        if len(x)<=k:
            return np.arange(len(x),dtype=np.int32)
        return np.argpartition(x,k-1)[:k].astype(np.int32)

    erow,ecol=zip(*((j,i) for j,g in enumerate(extra) for i in g)) if extra else ([],[])
    X=csc_matrix((np.ones(len(erow)),(erow,ecol)),shape=(len(extra),n))
    servicejob=np.array(job,dtype=np.int32)
    shiftcost=np.array(offset,dtype=np.int64)

    class Pool:
        def __init__(self,buf):
            self.buf=buf
            starts=array('i'); lens=array('i'); variants=array('i'); cost=array('q')
            p=0
            while p<len(buf):
                size=buf[p]
                end=p+size+1
                if end>len(buf) or size<3:
                    break
                starts.append(p); lens.append((size-1)//2)
                cost.append(sum(c[a] for a in buf[p+1:end])-c[idle])
                variants.extend(si[a] for a in buf[p+2:end-1:2])
                p=end
            self.starts=np.frombuffer(starts,dtype=np.int32)
            self.length=np.frombuffer(lens,dtype=np.int32)
            N=len(lens)
            self.I=np.arange(N,dtype=np.int32)
            self.single=self.I[self.length==1]
            ip=np.empty(N+1,dtype=np.int32); ip[0]=0
            np.cumsum(self.length,out=ip[1:])
            ii=np.frombuffer(variants,dtype=np.int32)
            jj=servicejob[ii]
            self.cost=(np.frombuffer(cost,dtype=np.int64)-np.add.reduceat(shiftcost[jj],ip[:-1]))/100000.
            self.unit=float(self.cost.min())
            aa=np.ones(len(ii))
            self.J=csc_matrix((aa,jj,ip),shape=(J,N))
            self.J.sort_indices()
            R=csc_matrix((aa,ii,ip),shape=(n,N))
            self.A=vstack((self.J,X@R),format='csc')
            self.jmask=np.bitwise_or.reduceat(np.left_shift(np.uint64(1),jj.astype(np.uint64)),ip[:-1])
            bb=np.left_shift(np.uint64(1),(ii%64).astype(np.uint64))
            self.vm=tuple(np.bitwise_or.reduceat(np.where(ii//64==j,bb,np.uint64(0)),ip[:-1]) for j in (0,1))

        def path(self,k):
            p=int(self.starts[k]); return tuple(self.buf[p+1:p+1+self.buf[p]])

        def fit(self,mask,I=None):
            m=full^mask
            if I is None:
                I=self.I; a,b=self.vm
            else:
                a,b=(z[I] for z in self.vm)
            return I[((a&np.uint64(m&lo64))==0)&((b&np.uint64(m>>64))==0)]

    triples=np.array(list(itertools.combinations(range(J),3)),dtype=np.int32).reshape(-1,3)
    ta,tb,tc=triples.T

    def separate(A,x,seen,limit):
        if not len(triples) or not limit:
            return []
        B=A.toarray()
        cross=(B*x)@B.T
        val=cross[ta,tb]+cross[ta,tc]+cross[tb,tc]
        if not np.any(val>1.000008):
            return []
        common=np.zeros((J,J,J))
        for k,w in enumerate(x):
            for a,b,d in itertools.combinations(np.flatnonzero(B[:,k]),3):
                common[a,b,d]+=w
        val-=2*common[ta,tb,tc]
        ii=np.flatnonzero(val>1.000008)
        out=[]
        for i in ii[np.argsort(-val[ii])]:
            mask=sum(1<<int(j) for j in triples[i])
            if mask not in seen:
                out.append(mask)
                if len(out)>=limit:
                    break
        return out

    def hits(jm,mask):
        z=jm&np.uint64(mask)
        return (z&(z-np.uint64(1)))!=0

    def cutrows(jm,cuts):
        rr,cc=[],[]
        for i,mask in enumerate(cuts):
            z=np.flatnonzero(hits(jm,mask))
            if len(z):
                rr.append(np.full(len(z),i,dtype=np.int32)); cc.append(z)
        if not cc:
            return csc_matrix((len(cuts),len(jm)))
        return csc_matrix((np.ones(sum(map(len,cc))),(np.concatenate(rr),np.concatenate(cc))),shape=(len(cuts),len(jm)))

    def relax(P,I,A,k,seed,until,limit=18,card=False,prior=()):
        z=np.ones(len(I)) if card else P.cost[I].copy()
        shift=float(z.min()) if k is not None else 0.
        z-=shift
        cols=np.unique(seed)
        cuts=list(prior)
        seen=set(prior)
        good=None
        jm=P.jmask[I]
        be=np.ones(J) if k is None else np.r_[np.ones(J),float(k)]
        ne=len(be)
        ident=eye(ne,format='csc')
        nr=A.shape[0]-J
        while len(cols) and act(until):
            F=A[:J,cols]
            U=A[J:,cols]
            if k is not None:
                F=vstack((F,csc_matrix(np.ones((1,len(cols))))),format='csc')
            if cuts:
                U=vstack((U,cutrows(jm[cols],cuts)),format='csc')
            nu=U.shape[0]
            eq=hstack((F,ident,-ident,csc_matrix((ne,nu))),format='csc')
            ub=hstack((U,csc_matrix((nu,2*ne)),-eye(nu,format='csc')),format='csc') if nu else None
            r=linprog(np.r_[z[cols],np.full(2*ne+nu,50000.)],A_eq=eq,b_eq=be,
                      A_ub=ub,b_ub=np.ones(nu) if nu else None,method='highs-ds',
                      options={'time_limit':max(.01,until-time.monotonic()),'threads':2,
                               'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-8})
            if not r.success:
                break
            pi=r.eqlin.marginals
            mu=np.minimum(r.ineqlin.marginals,0.)
            rc=z-A.T@np.r_[pi[:J],mu[:nr]]
            if k is not None:
                rc-=pi[-1]
            for mask,y in zip(cuts,mu[nr:]):
                if y:
                    rc[hits(jm,mask)]-=y
            delta=min(0.,float(rc.min()))
            lb=float(pi@be+mu.sum()+delta*(J if k is None else k)+shift*(k or 0))
            x=r.x[:len(cols)]
            active=x>1e-8
            supp=cols[active]
            feas=r.x[len(cols):].sum()<1e-7
            integral=np.max(abs(x-np.rint(x)))<1e-7
            if feas and integral:
                export(P.path(j) for j in I[cols[x>.5]])
            if good is None or lb>=good[0]-1e-8:
                good=lb,rc-delta,supp,tuple(cuts)
            if not card and k is not None and lb>=cutoff()-EPS:
                break
            if delta < -1e-8:
                rc[cols]=np.inf
                idx=top(rc,850 if len(cols)<12000 else 1500)
                idx=idx[rc[idx]<-1e-8]
                if len(idx):
                    cols=np.union1d(cols,idx)
                    continue
            if not feas or integral or len(cuts)>=limit:
                break
            new=separate(A[:J,supp],x[active],seen,min(8,limit-len(cuts)))
            if not new:
                break
            cuts.extend(new); seen.update(new)
        return good

    def run_mip(z,integ,ub,A,lo,hi,until):
        if not act(until):
            return None,False
        r=milp(z,integrality=integ,bounds=Bounds(0,ub),constraints=LinearConstraint(A,lo,hi),
               options={'threads':2,'time_limit':max(.01,until-time.monotonic()),'mip_rel_gap':0.,
                        'mip_abs_gap':1e-7,'mip_feasibility_tolerance':1e-8})
        return r.x,r.status in (0,2)

    def integer(P,I,lo,hi,until,cuts=(),improve=True):
        if not len(I) or lo>hi:
            return True
        if not act(until):
            return False
        A=P.A[:,I]
        z=P.cost[I].copy()
        sh=float(z.min()) if lo==hi else 0.
        z-=sh
        mats=[A,csc_matrix(np.ones((1,len(I))))]
        lhs=[np.r_[np.ones(J),np.full(A.shape[0]-J,-np.inf),lo]]
        rhs=[np.r_[np.ones(A.shape[0]),hi]]
        if cuts:
            mats.append(cutrows(P.jmask[I],cuts)); lhs.append(np.full(len(cuts),-np.inf)); rhs.append(np.ones(len(cuts)))
        if improve and math.isfinite(best):
            mats.append(csc_matrix(z.reshape(1,-1)))
            lhs.append(np.array([-np.inf])); rhs.append(np.array([cutoff()-sh*lo-.000004]))
        x,done=run_mip(z,np.ones(len(I),dtype=np.uint8),np.ones(len(I)),vstack(mats,format='csc'),
                       np.concatenate(lhs),np.concatenate(rhs),until)
        if x is not None and np.max(abs(x-np.rint(x)))<.0001:
            export(P.path(j) for j in I[x>.5])
        return done

    def screen(P,I,lb,rc):
        gap=cutoff()-lb
        keep=np.flatnonzero(rc<=gap+EPS)
        if not len(keep):
            return keep
        cover=P.J[:,I[keep]].tocoo()
        low=np.full(J,np.inf)
        np.minimum.at(low,cover.row,(rc[keep]/P.length[I[keep]])[cover.col])
        return keep if low.sum()<=gap+EPS else keep[:0]

    global_lp={}

    def master(P,I,k,until,effort,root=False,inherited=None):
        if not len(I) or int(np.bitwise_or.reduce(P.jmask[I]))!=(1<<J)-1 or int(P.length[I].max())*k<J:
            return True,math.inf
        if not act(until):
            return False,-math.inf
        cuts=()
        if inherited is not None:
            oldlb,oldrc,cuts=inherited
            keep=screen(P,I,oldlb,oldrc)
            if not len(keep):
                return True,oldlb
            I=I[keep]
            seed=top(oldrc[keep],1000+effort*650)
        else:
            oldlb=-math.inf
            seed=top(P.cost[I]/P.length[I],1250+effort*900)
        seed=np.union1d(seed,np.flatnonzero(P.length[I]==1))
        A=P.A if I is P.I else P.A[:,I]
        now=time.monotonic()
        sol=relax(P,I,A,k,seed,now+(until-now)*(.43 if root else .35),
                  max(len(cuts),(7,17,32,52)[effort]),prior=cuts)
        if sol is None:
            lb=oldlb
            rc=P.cost[I]/P.length[I]
            supp=seed
            take=np.arange(len(I),dtype=np.int32)
        else:
            newlb,rc,supp,cuts=sol
            lb=max(oldlb,newlb)
            if root:
                global_lp[k]=(newlb,rc,cuts)
            take=screen(P,I,newlb,rc)
            if not len(take) or lb>=cutoff()-EPS:
                return True,lb
        want=(3500,11500,34000,95000)[effort]
        if root:
            want=max(want,12000)
        phase=2200+1500*effort
        if len(take)>phase*2 and until-time.monotonic()>9:
            small=np.union1d(take[top(rc[take],phase)],supp)
            now=time.monotonic()
            integer(P,I[small],k,k,now+min(15.,(until-now)*.22),cuts)
            if sol is not None:
                take=screen(P,I,sol[0],rc)
                if not len(take):
                    return True,lb
        select=np.union1d(take[top(rc[take],want)],supp)
        done=integer(P,I[select],k,k,until,cuts)
        return done and len(take)<=want,lb

    dc=np.array([min((y[1] for y in flat(dep[i])),default=np.inf)-c[idle]-offset[job[i]] for i in range(n)])
    tc0=np.array([min((y[1] for y in flat(ret[i])),default=np.inf) for i in range(n)])
    W=np.full((n,n),np.inf)
    for i in range(n):
        for j,dd in adj[i].items():
            W[i,j]=min(y[1] for y in flat(dd))-offset[job[j]]
    zz=tc0.copy()
    for i in reversed(range(n)):
        for j in adj[i]:
            zz[i]=min(zz[i],W[i,j]+zz[j])
    safe=float((dc+zz).min())/100000.

    def countmax():
        if safe>0 and math.isfinite(best):
            return min(fleet,math.floor((cutoff()-.000004)/safe))
        return fleet

    # Arc model. A service variant has at most one selected incoming arc,
    # so the accumulated energy variable is attached to exactly one duty.
    def compact(klo,khi,until):
        if not redundant or not act(until):
            return False
        if klo>khi:
            return True
        E=[]
        for i in range(n):
            if not allowed&bit[i]:
                continue
            E.extend((n,i,en,co-c[idle]-offset[job[i]],a) for en,co,a in flat(dep[i]))
            E.extend((i,n+1,en,co,a) for en,co,a in flat(ret[i]))
            for j,dd in adj[i].items():
                if allowed&~ban[i]&bit[j]:
                    E.extend((i,j,en,co-offset[job[j]],a) for en,co,a in flat(dd))
        E.sort(key=lambda x:(-1 if x[0]==n else x[0],x[1]))
        pre,suf=[math.inf]*(n+2),[math.inf]*(n+2)
        pre[n]=0; suf[n+1]=0
        for i,j,en,_,_ in E:
            pre[j]=min(pre[j],pre[i]+en)
        for i,j,en,_,_ in reversed(E):
            suf[i]=min(suf[i],en+suf[j])
        E=[(i,j,en,co,a) for i,j,en,co,a in E if pre[i]+en+suf[j]<=cap]
        N=len(E)
        if not N:
            return True
        ins,outs=[[] for _ in pre],[[] for _ in pre]
        for a,(i,j,*_) in enumerate(E):
            ins[j].append(a); outs[i].append(a)

        def extract(sel):
            nxt={E[a][0]:a for a in sel if E[a][0]!=n}
            pp=[]
            for a in sel:
                if E[a][0]!=n:
                    continue
                p=[]
                while True:
                    _,j,_,_,arc=E[a]
                    p.append(arc)
                    if j==n+1:
                        break
                    p.append(service[j])
                    if j not in nxt:
                        return
                    a=nxt[j]
                pp.append(p)
            export(pp)

        try:
            from ortools.sat.python import cp_model as cp
        except ImportError:
            cp=None
        if cp is not None and until-time.monotonic()>12:
            mdl=cp.CpModel()
            x=[mdl.NewBoolVar('x'+str(i)) for i in range(N)]
            q=[mdl.NewIntVar(int(pre[i]),int(cap-suf[i]),'e'+str(i)) if ins[i] and outs[i] else None for i in range(n)]
            for i in range(n):
                mdl.Add(sum(x[a] for a in ins[i])==sum(x[a] for a in outs[i]))
            for row in jobs:
                mdl.AddExactlyOne([x[a] for i in row for a in ins[i]])
            for row in extra:
                mdl.AddAtMostOne([x[a] for i in row for a in ins[i]])
            mdl.AddLinearConstraint(sum(x[a] for a in outs[n]),klo,khi)
            for a,(i,j,en,_,_) in enumerate(E):
                if j==n+1:
                    if q[i] is not None:
                        mdl.Add(q[i]<=cap-en).OnlyEnforceIf(x[a])
                elif i==n:
                    if q[j] is not None:
                        mdl.Add(q[j]==en).OnlyEnforceIf(x[a])
                elif q[i] is not None and q[j] is not None:
                    mdl.Add(q[j]==q[i]+en).OnlyEnforceIf(x[a])
            obj=sum(a[3]*b for a,b in zip(E,x))
            if math.isfinite(best):
                mdl.Add(obj<=int(best-base)-1)
            mdl.Minimize(obj)
            if incumbent:
                hint={a for p in incumbent for a in p[::2]}
                for a,entry in enumerate(E):
                    mdl.AddHint(x[a],int(entry[4] in hint))
            class Save(cp.CpSolverSolutionCallback):
                def on_solution_callback(self):
                    extract([a for a,z in enumerate(x) if self.Value(z)])
            eng=cp.CpSolver()
            eng.parameters.num_search_workers=2
            eng.parameters.max_time_in_seconds=max(.1,(until-time.monotonic())*.69)
            status=eng.Solve(mdl,Save())
            if status in (cp.OPTIMAL,cp.INFEASIBLE):
                return True
        if not act(until):
            return False
        rr,cc,vv,lb,ub=[],[],[],[],[]
        def row(items,lo,hi):
            i=len(lb)
            for a,w in items:
                if w:
                    rr.append(i); cc.append(a); vv.append(w)
            lb.append(lo); ub.append(hi)
        span=np.array([0. if i==n else (cap-en-suf[j]-pre[i])/100000 for i,j,en,_,_ in E])
        for i in range(n):
            row(itertools.chain(((a,1) for a in ins[i]),((a,-1) for a in outs[i])),0.,0.)
            row(itertools.chain(((a,(E[a][2]+pre[E[a][0]]-pre[i])/100000) for a in ins[i]),
                                ((N+a,1) for a in ins[i] if span[a]),
                                ((N+a,-1) for a in outs[i] if span[a])),0.,0.)
        for group in jobs:
            row(((a,1) for i in group for a in ins[i]),1.,1.)
        for group in extra:
            row(((a,1) for i in group for a in ins[i]),-np.inf,1.)
        row(((a,1) for a in outs[n]),klo,khi)
        z=np.array([a[3] for a in E],dtype=float)/100000.
        sh=min((z[a] for a in outs[n]),default=0.) if klo==khi else 0.
        z[outs[n]]-=sh
        if math.isfinite(best):
            row(enumerate(z),-np.inf,cutoff()-sh*klo-.000004)
        for a,w in enumerate(span):
            if w>0:
                row(((N+a,1),(a,-w)),-np.inf,0.)
        A=coo_matrix((vv,(rr,cc)),shape=(len(lb),2*N)).tocsc()
        x,done=run_mip(np.r_[z,np.zeros(N)],np.r_[np.ones(N,dtype=np.uint8),np.zeros(N,dtype=np.uint8)],
                       np.r_[np.ones(N),span],A,np.array(lb),np.array(ub),until)
        if x is not None and np.max(abs(x[:N]-np.rint(x[:N])))<.0001:
            extract(np.flatnonzero(x[:N]>.5))
        return done

    now=time.monotonic()
    buf,complete=enumerate_routes(allowed,min(END,now+min(85.,.17*(END-now))),950000 if exe else 260000)
    if not buf or not act(END):
        if act(END):
            compact(1,fleet,END)
        return
    P=Pool(buf)
    if complete:
        safe=P.unit
    horizon=END-time.monotonic()
    warm=np.union1d(P.single,top(P.cost/P.length,5700))
    if incumbent:
        present=np.zeros(len(P.I),dtype=bool)
        for p in incumbent:
            ss=[si[a] for a in p[1:-1:2]]
            jm=sum(1<<job[i] for i in ss)
            sm=sum(bit[i] for i in ss)
            present[P.fit(sm,P.I[P.jmask==np.uint64(jm)])]=True
        warm=np.union1d(warm,np.flatnonzero(present))
    lp=relax(P,P.I,P.A,None,warm,min(END,time.monotonic()+min(53.,horizon*.085)),18,True)
    nominal=max(1,math.ceil(lp[0]-EPS)) if lp else 1
    lower=nominal if complete else 1
    if lp:
        warm=np.union1d(warm,lp[2])
    integer(P,warm,nominal,countmax(),min(END,time.monotonic()+min(42.,horizon*.075)),improve=False)

    solved=set()
    near=nominal if complete else min(nominal,len(incumbent) or nominal)
    for k in range(near,fleet+1):
        if not act(END) or k>countmax() or k>near+4:
            break
        now=time.monotonic()
        slot=min(172. if k==near else 103.,max(.25,(END-now)*(.18 if k==near else .12)))
        done,_=master(P,P.I,k,now+slot,2,root=True)
        if complete and done:
            solved.add(k)
        if len(incumbent)<=k and k>=near+1:
            break
    if complete and all(k in solved for k in range(lower,countmax()+1)):
        return

    if not complete and END-time.monotonic()>25:
        now=time.monotonic()
        if compact(lower,countmax(),min(END,now+min(290.,(END-now)*.21))):
            return

    def neighborhoods(until,rounds):
        for turn in range(rounds):
            if not incumbent or not act(until):
                break
            pp=list(incumbent)
            if len(pp)<=2:
                break
            rng.shuffle(pp)
            pp.sort(key=lambda p:sum(c[a] for a in p)*rng.uniform(.65,1.4)/len(p),reverse=True)
            free=min(len(pp),max(3,round(len(pp)*(.51+.11*(turn%4)))))
            locks=pp[free:]
            if not locks:
                continue
            locked=0
            banned=0
            lockcols=[]
            for p in locks:
                seq=[si[a] for a in p[1:-1:2]]
                vm=sum(bit[i] for i in seq)
                jm=sum(1<<job[i] for i in seq)
                locked |= jm
                for i in seq:
                    banned |= ban[i]|bit[i]
                lockcols.append(P.fit(vm,P.I[P.jmask==np.uint64(jm)]))
            if any(not len(x) for x in lockcols):
                continue
            I=P.fit(allowed&~banned,P.I[(P.jmask&np.uint64(locked))==0])
            I=np.unique(np.concatenate([I]+lockcols))
            k=max(lower,len(pp)-(turn%3==0))
            if k>countmax() or k in solved:
                continue
            inherit=None
            if complete and k in global_lp:
                lb,rc,cuts=global_lp[k]; inherit=lb,rc[I],cuts
            now=time.monotonic()
            master(P,I,k,min(until,now+min(26.,max(.25,(until-now)/(rounds-turn)))),1,inherited=inherit)

    now=time.monotonic()
    neighborhoods(min(END,now+min(92.,.12*(END-now))),8)

    def matching(p,k):
        a=np.empty((J+k,J+k))
        a[:J,:J]=W[np.ix_(p,p)]
        a[:J,J:]=tc0[p,None]
        a[J:,:J]=dc[None,p]
        a[J:,J:]=np.inf
        try:
            q,r=linear_sum_assignment(a)
            return float(a[q,r].sum())/100000.
        except ValueError:
            return math.inf

    serial=itertools.count()
    heap=[]

    def push(k,rec,depth,attempt,lb):
        rec=[(a,m) for a,m in rec if a<cutoff()-EPS]
        if not rec or k in solved or k>countmax():
            return
        lb=max(lb,min(x[0] for x in rec))
        if lb>=cutoff()-EPS:
            return
        vm=sum(bit[si[a]] for p in incumbent for a in p[1:-1:2])
        dist=min((x[1]^vm).bit_count() for x in rec)
        center=len(incumbent) or near
        key=(attempt,.55*abs(k-center),lb,dist,-len(rec),next(serial))
        heapq.heappush(heap,(key,k,rec,depth,attempt,lb))

    ptn=[(mask,np.array(p,dtype=np.int32)) for mask,p in patterns]
    now=time.monotonic()
    matchend=min(END,now+min(55.,.095*(END-now)))
    for k in range(lower,countmax()+1):
        if k in solved:
            continue
        lb=max(safe*k,global_lp[k][0] if complete and k in global_lp else -math.inf)
        if lb>=cutoff()-EPS:
            continue
        rec=[]
        for mask,p in ptn:
            z=max(lb,matching(p,k)) if act(matchend) else lb
            if z<cutoff()-EPS:
                rec.append((z,mask))
        push(k,rec,0,0,lb)

    def split(rec):
        cnt=[0]*n
        for _,m in rec:
            while m:
                b=m&-m; m-=b; cnt[b.bit_length()-1]+=1
        i=min(range(n),key=lambda i:abs(2*cnt[i]-len(rec)))
        if cnt[i] in (0,len(rec)):
            return ()
        a,b=[],[]
        for row in rec:
            (a if row[1]&bit[i] else b).append(row)
        return a,b

    it=0
    while heap and act(END):
        _,k,rec,depth,attempt,lb=heapq.heappop(heap)
        if k>countmax() or k in solved or lb>=cutoff()-EPS:
            continue
        rec=[(x,m) for x,m in rec if x<cutoff()-EPS]
        if not rec:
            continue
        mask=0
        for _,m in rec:
            mask |= m
        if not complete and len(rec)>1 and depth<3:
            halves=split(rec)
            if halves:
                for part in halves:
                    push(k,part,depth+1,attempt,lb)
                continue
        now=time.monotonic()
        left=END-now
        effort=min(3,attempt+int(depth<3))
        span=min(left,(23.,49.,108.,240.,470.)[min(4,attempt)]+(13. if depth<3 else 0.))
        if len(heap)>9:
            span=min(span,max(1.4,4.*left/(len(heap)+1)))
        until=min(END,now+span)
        if complete:
            Q,I,exhaustive=P,P.fit(mask),True
        else:
            newbuf,exhaustive=enumerate_routes(mask,min(until-.08,now+min(40.,.34*span)),
                                                (105000,185000,340000,600000)[min(attempt,3)])
            if newbuf:
                Q=Pool(newbuf); I=Q.I
            else:
                Q=P; I=P.fit(mask); exhaustive=False
        inherit=None
        if complete and k in global_lp:
            z,rc,cuts=global_lp[k]; inherit=z,rc[I],cuts
        done,z=master(Q,I,k,until,effort,inherited=inherit)
        if exhaustive:
            lb=max(lb,z)
            if done or lb>=cutoff()-EPS:
                continue
        halves=split(rec) if len(rec)>1 else ()
        if halves:
            for part in halves:
                push(k,part,depth+1,attempt,lb)
        else:
            push(k,rec,depth,attempt+1,lb)
        it+=1
        if it%13==0 and END-time.monotonic()>70:
            neighborhoods(min(END,time.monotonic()+29),3)
    if not incumbent and act(END):
        compact(1,fleet,END)


if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='bus-duties-') as workdir:
        solve(workdir)
