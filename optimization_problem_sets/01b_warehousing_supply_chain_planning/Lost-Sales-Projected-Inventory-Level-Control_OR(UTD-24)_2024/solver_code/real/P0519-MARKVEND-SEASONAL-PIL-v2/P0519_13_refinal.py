from common import *
from collections import Counter,defaultdict
import numpy as np
from numba import njit
from decimal import Decimal as D,localcontext
d=read(CASE/'public/instance.json')
M=10**6
T=10000 # micro-packs per tick
K=20000 # grid step for conditional expectation
profiles=d['profiles'];n=len(profiles)
L=defaultdict(list)
for i,(key,s,c,obs)in enumerate(profiles):L[tuple(key)].append(i)
starts=np.array([v[0]for v in L.values()]+[n],dtype=np.int64)
fee=np.array([v[2]for v in profiles],dtype=np.int64)
sec=np.array([v[1]-1 for v in profiles],dtype=np.int64)
budget=np.array([d['pool_ticks'][str(i+1)]for i in range(6)],dtype=np.int64)
obs=np.array(d['draws_micropacks'],dtype=np.int64)
x=np.array(incumbent()['decisions'],dtype=np.int64)
assert all(nodes==list(range(nodes[0],nodes[0]+len(nodes)))for nodes in L.values())
assert d['cycles']==28 and d['warmup']==4 and d['max_tick']==2500
# For cell k, store a lower grid value floor(M G(kK/M)) - 1 or smaller.
# For m>0, G(x)=x-m+exp(-2x)/2 * sum_{p=0}^{2m-1} (2m-p)(2x)^p/p!.
mmax=max(max(v[-1]) for v in profiles)
extent=(25+mmax+3)*M//K+1
gg=np.zeros((mmax+1,extent),dtype=np.int64)
with localcontext()as ctx:
    ctx.prec=55
    for j in range(extent):
        z=D(j*K)/M*2
        gg[0,j]=j*K
        q=(-z).exp()
        cum=D(0);tail=D(0)
        for u in range(1,2*mmax+1):
            cum+=q;tail+=cum
            q*=z/u
            if u%2==0:gg[u//2,j]=max(0,int((z-u+tail)*M/2)-1)
G=np.empty((n,extent),dtype=np.int32)
for i,(_,_,_,seq)in enumerate(profiles):
    G[i]=np.sum(gg[seq],axis=0)//len(seq)
# True value at each grid node lies between G and G+3 micro-packs.
@njit
def approx(row,x):
    k=x//K
    w=x-k*K
    l=int(row[k])
    h=int(row[k+1])
    up=l+4+(h-l)*w//K
    down=max(l,h+w-K)
    if k>0:down=max(down,l+(l-int(row[k-1])-3)*w//K)
    down=max(down,h-((int(row[k+2])+3-h)*(K-w)+K-1)//K)
    return max(0,down),min(x,up)
@njit
def quick(row,x):
    k=x//K
    return row[k]+1+(row[k+1]-row[k])*(x-k*K)/K
@njit
def local(G,sec,fee,obs,start,v):
    m=len(v)
    cost=0.
    inv=0.
    for t in range(28):
        for k in range(m):
            i=start+k
            j=start+(k+1)%m
            q=max(0.,v[(k+1)%m]*T-quick(G[i],int(inv)))
            y=obs[i,t]
            if t>=4:cost+=max(400*(inv-y),fee[i]*(y-inv))
            inv=max(inv-y,0.)+q
    return cost

import gurobipy as gp
import scipy.sparse as sp
@njit
def moves(G,sec,fee,obs,starts,x,price,step):
    n=len(starts)-1
    K=18
    costs=np.full((n,K),1e24)
    values=np.full((n,K),1e24)
    delta=np.zeros((n,K,6),np.int64)
    for lane in range(n):
        i=starts[lane]
        j=starts[lane+1]
        m=j-i
        v=x[i:j].copy()
        center=v.copy()
        old=local(G,sec,fee,obs,i,v)
        for k in range(3**m):
            a=k;shift=0.;change=False
            for r in range(m):
                dz=(a%3-1)*step
                a//=3
                v[r]=center[r]+dz
                shift+=price[sec[i+r]]*T*dz
                if dz!=0:change=True
            if not change or np.min(v)<0 or np.max(v)>2500 or np.max(v)-np.min(v)>100:continue
            diff=local(G,sec,fee,obs,i,v)-old
            reduced=diff+shift
            if reduced>=costs[lane,-1]:continue
            l=K-1
            while l and reduced<costs[lane,l-1]:
                costs[lane,l]=costs[lane,l-1]
                values[lane,l]=values[lane,l-1]
                delta[lane,l]=delta[lane,l-1]
                l-=1
            costs[lane,l]=reduced
            values[lane,l]=diff/1.e8
            for r in range(m):delta[lane,l,sec[i+r]]=v[r]-center[r]
    return values,delta
price=np.array([30334.,29630.,31789.,32174.,31759.,27877.])
lane=np.repeat(np.arange(len(starts)-1),np.diff(starts))
with gp.Env(empty=True)as env:
    env.setParam('OutputFlag',0);env.start()
    for k,step in enumerate([12,8,6,4,3,2,1,1]*4):
        if remaining()<60:break
        v,D=moves(G,sec,fee,obs,starts,x,price,step)
        ii,jj=np.where(v<1.e20)
        c=v[ii,jj]
        A=D[ii,jj]
        slack=budget-np.bincount(sec,weights=x,minlength=6)
        nodes=sp.csr_matrix((np.ones(len(ii)),(ii,np.arange(len(ii)))),shape=(len(starts)-1,len(ii)))
        model=gp.Model(env=env)
        model.Params.Threads=1
        model.Params.TimeLimit=max(1,min(30,remaining()-30))
        model.Params.SoftMemLimit=.4
        z=model.addMVar(len(ii),vtype=gp.GRB.BINARY,obj=c)
        z.Start=np.zeros(len(ii))
        model.addMConstr(nodes,z,'<',np.ones(len(starts)-1))
        model.addMConstr(sp.csr_matrix(A.T),z,'<',slack)
        model.optimize()
        if model.SolCount==0:break
        print('step',step,'status',model.Status,'objective change',model.ObjVal,'moves',len(ii))
        chosen=(z.X>.5)
        y=np.zeros((len(starts)-1,6),dtype=np.int64)
        y[ii[chosen]]=A[chosen]
        x+=y[lane,sec]
        print('remaining',remaining(),'room',budget-np.bincount(sec,weights=x))
        model.dispose()
        if chosen.any() and (k%4==3 or remaining()<80):submit({'decisions':x.tolist()},'joint capacity-constrained PIL integer exchange round '+str(k+1))
