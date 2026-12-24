"""Flexible shuttle assignment by exact earliest-clock projection and relocation."""
import time
from pathlib import Path
import numpy as np
from numba import njit

P=2670;B=201;S=12;K=3;H=K*B;INF=1.e14
@njit
def eval_bus(b,on,off,want,count,meta,A,D,save):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 fee=0.
 prior=0.
 gap=False
 tmp=np.empty(S)
 for k in range(K):
  h=b*K+k
  src=start[h]
  fresh=src==0
  live=not fresh or count[h]>0
  if gap and live:return INF
  if not live:
   gap=True
   if not save:
    for i in range(k+1,K):
     if count[b*K+i]:return INF
    return fee
  else:fee+=rate[b]
  # The smallest possible arrival ensuring that all later time requests
  # stay reachable even at maximum allowable travel and dwell.
  need=0.
  for s in range(S-1,src-1,-1):
   if s+1<S:
    need-=hi[b,s]
    if on[h,s]+off[h,s]>0 or (s==src and not fresh and typ[b]==1):need-=6.
   need=max(need,want[h,s])
   tmp[s]=need
  arrival=max(base[b] if k==0 else prior+2.4,tmp[src])
  if live and fresh and arrival>92.+1.e-9:return INF
  if not fresh and arrival>old[b]+1.e-9:return INF
  q=0
  if not fresh:
   for j in range(src):q+=on[h,j]
  for s in range(src,S):
   n=on[h,s];m=off[h,s];q+=n-m
   if q>cap[b] or q<0:return INF
   dwell=max(.16*n,.11*m)
   if dwell>6.:return INF
   dep=arrival+dwell
   if s==src and not fresh and typ[b]==1:dep=max(dep,18.)
   if s+1<S:dep=max(dep,tmp[s+1]-hi[b,s])
   fee+=.85*(n+m)*arrival
   if save:A[h,s]=arrival;D[h,s]=dep
   if s+1<S:arrival=max(tmp[s+1],dep+lo[b,s])
   else:prior=dep
 return fee

@njit
def add(p,h,on,off,want,count,assign,meta):
 o=meta[0][p];z=meta[1][p];n=meta[2][p]
 assign[p]=h;on[h,o]+=n;off[h,z]+=n;count[h]+=1
 if p<P:want[h,o]=max(want[h,o],meta[3][p])

@njit
def remove(p,h,on,off,want,count,assign,meta):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 o=org[p];z=dest[p];n=size[p]
 assign[p]=-1;on[h,o]-=n;off[h,z]-=n;count[h]-=1
 if want[h,o]==request[p]:
  w=0.
  for i in range(P):
   if assign[i]==h and org[i]==o:w=max(w,request[i])
  want[h,o]=w

@njit
def run(meta,assignment,order,rounds,seed,temp):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 np.random.seed(seed)
 on=np.zeros((H,S),np.int32);off=on.copy();want=np.zeros((H,S));count=np.zeros(H,np.int32)
 A=np.zeros((H,S));D=A.copy();assign=assignment.copy()
 for i in range(len(assign)):
  if assign[i]>=0:add(i,assign[i],on,off,want,count,assign,meta)
 fee=np.empty(B)
 for b in range(B):
  fee[b]=eval_bus(b,on,off,want,count,meta,A,D,False)
 total=fee.sum();best=total if np.min(assign)>=0 else INF
 pick=assign.copy()
 for it in range(rounds):
  if it:np.random.shuffle(order)
  strength=temp*(1.-it/max(1.,rounds-1.))**2
  for p in order:
   prev=assign[p];o=org[p];z=dest[p];n=size[p]
   stay=0.
   if prev>=0:
    u=prev//K
    if count[prev]==1 and (prev%K or not start[prev]) and prev%K<2 and count[prev+1]>0:continue
    remove(p,prev,on,off,want,count,assign,meta)
    reduced=eval_bus(u,on,off,want,count,meta,A,D,False)
    stay=fee[u]-reduced;fee[u]=reduced
   least=INF;besth=-1;trueval=0.
   for b in range(B):
    for k in range(K):
     h=b*K+k
     if k and count[h-1]==0:break
     if o<start[h] or (start[h]>0 and o==start[h] and request[p]>old[b]):continue
     before=want[h,o]
     on[h,o]+=n;off[h,z]+=n;count[h]+=1;want[h,o]=max(before,request[p])
     val=eval_bus(b,on,off,want,count,meta,A,D,False)-fee[b]
     on[h,o]-=n;off[h,z]-=n;count[h]-=1;want[h,o]=before
     diff=val
     if strength>0:diff+=strength*np.random.random()
     elif h==prev:diff-=1.e-8
     if diff<least:least=diff;besth=h;trueval=val
   if least>=INF/2:return assignment,A,D,INF
   add(p,besth,on,off,want,count,assign,meta)
   fee[besth//K]+=trueval;total+=trueval-stay
  if total<best-1.e-7:
   best=total;pick=assign.copy()
 on[:]=0;off[:]=0;want[:]=0;count[:]=0
 for i in range(len(pick)):add(i,pick[i],on,off,want,count,pick,meta)
 val=0.
 for b in range(B):val+=eval_bus(b,on,off,want,count,meta,A,D,True)
 return pick,A,D,val

@njit
def move(i,h,on,off,want,count,assign,meta,members):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 g=assign[i];o=org[i]
 count[g]-=1;on[g,o]-=size[i];off[g,dest[i]]-=size[i]
 latest=0.
 for k in range(count[g]+1):
  p=members[g,k]
  if p==i:members[g,k]=members[g,count[g]]
  elif p<P and org[p]==o:latest=max(latest,request[p])
 want[g,o]=latest
 members[h,count[h]]=i;add(i,h,on,off,want,count,assign,meta)

@njit
def anneal(meta,assignment,neighbors,seed,temp,iters):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 np.random.seed(seed)
 on=np.zeros((H,S),np.int32);off=on.copy();want=np.zeros((H,S));count=np.zeros(H,np.int32)
 A=np.zeros((H,S));D=A.copy();assign=assignment.copy()
 members=np.zeros((H,512),np.int32)
 for i in range(len(assign)):
  h=assign[i];members[h,count[h]]=i
  add(i,h,on,off,want,count,assign,meta)
 fee=np.empty(B)
 for b in range(B):fee[b]=eval_bus(b,on,off,want,count,meta,A,D,False)
 total=fee.sum();best=total;pick=assign.copy()
 ids=np.empty(512,np.int32);source=np.empty(512,np.int32)
 for it in range(iters):
  x=np.random.randint(P)
  y=neighbors[x,np.random.randint(100 if it%4 else 300)]
  g=assign[x];h=assign[y]
  op=np.random.randint(20)
  if op==0:h=np.random.randint(H)
  a=g//K;b=h//K
  if a==b:continue
  m=0
  if op<13:
   ids[m]=x;source[m]=g;m+=1
   if op>=8:ids[m]=y;source[m]=h;m+=1
  else:
   low=np.random.randint(11);high=11
   if op<15:low=org[x];high=low+np.random.randint(1,4)
   if op>=18:low=0
   for v in (g,h):
    for j in range(count[v]):
     p=members[v,j]
     if p<P and low<=org[p]<high:
      ids[m]=p;source[m]=v;m+=1
  if not m:continue
  ok=True
  for z in range(m):
   if org[ids[z]]<start[g+h-source[z]]:ok=False;break
  if not ok:continue
  for z in range(m):move(ids[z],g+h-source[z],on,off,want,count,assign,meta,members)
  va=eval_bus(a,on,off,want,count,meta,A,D,False)
  vb=eval_bus(b,on,off,want,count,meta,A,D,False)
  diff=va+vb-fee[a]-fee[b]
  if diff<1.e-8 or np.random.random()<np.exp(-diff/(.012+temp*(1.-it/iters)**1.5)):
   total+=diff;fee[a]=va;fee[b]=vb
   if total<best-1.e-6:best=total;pick=assign.copy()
  else:
   for z in range(m):move(ids[z],source[z],on,off,want,count,assign,meta,members)
 on[:]=0;off[:]=0;want[:]=0;count[:]=0
 for i in range(len(pick)):add(i,pick[i],on,off,want,count,pick,meta)
 val=0.
 for b in range(B):val+=eval_bus(b,on,off,want,count,meta,A,D,True)
 assert abs(best-val)<1.e-4
 return pick,A,D,val

@njit
def cross(meta,assignment,cut):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 on=np.zeros((H,S),np.int32);off=on.copy();want=np.zeros((H,S));count=np.zeros(H,np.int32)
 A=np.zeros((H,S));D=A.copy();assign=assignment.copy()
 for i in range(P,len(assign)):add(i,assign[i],on,off,want,count,assign,meta)
 for i in range(P):
  if assignment[i]%K<cut:add(i,assign[i],on,off,want,count,assign,meta)
 src=on.copy();sink=off.copy();w=want.copy();cnt=count.copy()
 left=np.full(B,S,np.int32)
 for i in range(P):
  h=assignment[i]
  if h%K<cut:continue
  if h%K==0:left[h//K]=min(left[h//K],org[i])
  add(i,h,on,off,want,count,assign,meta)
 on-=src;off-=sink;want-=w;count-=cnt
 costs=np.full((B,B),INF)
 q=src.copy();r=sink.copy();z=w.copy();num=cnt.copy()
 for b in range(B):
  for d in range(B):
   if left[d]<start[3*b]:continue
   for t in range(cut,K):
    g=K*b+t;h=K*d+t
    num[g]=cnt[g]+count[h]
    for j in range(S):
     q[g,j]=src[g,j]+on[h,j]
     r[g,j]=sink[g,j]+off[h,j]
     z[g,j]=w[g,j]+want[h,j]
   costs[b,d]=eval_bus(b,q,r,z,num,meta,A,D,False)
 return costs

def assign_runs(meta,prior,cut):
 from scipy.optimize import linear_sum_assignment
 cost=cross(meta,prior,cut)
 b,d=linear_sum_assignment(cost)
 if cost[b,d].sum()<np.trace(cost)-1.e-7:
  order=np.empty(B,np.int32);order[d]=b
  rows=np.flatnonzero(prior[:P]%K>=cut)
  prior[rows]=K*order[prior[rows]//K]+prior[rows]%K
 return prior

@njit
def ruin(meta,assignment,neighbors,seed,iters,temp):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 np.random.seed(seed)
 on=np.zeros((H,S),np.int32);off=on.copy();want=np.zeros((H,S));count=np.zeros(H,np.int32)
 A=np.zeros((H,S));D=A.copy();assign=assignment.copy()
 for i in range(len(assign)):add(i,assign[i],on,off,want,count,assign,meta)
 fee=np.empty(B)
 for b in range(B):fee[b]=eval_bus(b,on,off,want,count,meta,A,D,False)
 total=fee.sum();best=total;pick=assign.copy()
 ids=np.empty(P,np.int32);bias=np.zeros(P)
 for it in range(iters):
  root=np.random.randint(P);h=assign[root]
  m=0;kind=np.random.randint(10)
  if kind<6:
   for p in range(P):
    if assign[p]==h or (kind==0 and assign[p]//K==h//K and assign[p]>=h):
     ids[m]=p;m+=1
  else:
   near=np.random.randint(6,37);ids[0]=root;m=1
   for j in range(near):
    p=neighbors[root,j]
    if np.random.random()<.45:
     ids[m]=p;m+=1
  if m<2:continue
  tx=on.copy();ty=off.copy();tw=want.copy();tn=count.copy();tr=assign.copy();fees=fee.copy()
  for j in range(m):
   p=ids[j];g=tr[p]
   remove(p,g,tx,ty,tw,tn,tr,meta)
  valid=True
  for j in range(m):
   b=assign[ids[j]]//K;fees[b]=eval_bus(b,tx,ty,tw,tn,meta,A,D,False)
   if fees[b]>INF/2:valid=False;break
  if not valid:continue
  np.random.shuffle(ids[:m])
  for j in range(m):
   p=ids[j];o=org[p];z=dest[p];n=size[p]
   least=INF;besth=-1;trueval=0.
   for b in range(B):
    for k in range(K):
     g=b*K+k
     if k and tn[g-1]==0:break
     if o<start[g] or (start[g]>0 and o==start[g] and request[p]>old[b]):continue
     before=tw[g,o]
     tx[g,o]+=n;ty[g,z]+=n;tn[g]+=1;tw[g,o]=max(before,request[p])
     val=eval_bus(b,tx,ty,tw,tn,meta,A,D,False)-fees[b]
     tx[g,o]-=n;ty[g,z]-=n;tn[g]-=1;tw[g,o]=before
     if val<least:least=val;besth=g;trueval=val
   if least>INF/2:valid=False;break
   add(p,besth,tx,ty,tw,tn,tr,meta);fees[besth//K]+=trueval
  if not valid:continue
  newvalue=fees.sum()
  if newvalue<total+1.e-7 or np.random.random()<np.exp((total-newvalue)/(.001+temp*(1.-it/iters)**2)):
   total=newvalue;on=tx;off=ty;want=tw;count=tn;assign=tr;fee=fees
   if total<best-1.e-7:best=total;pick=assign.copy()
 on[:]=0;off[:]=0;want[:]=0;count[:]=0
 for i in range(len(pick)):add(i,pick[i],on,off,want,count,pick,meta)
 val=0.
 for b in range(B):val+=eval_bus(b,on,off,want,count,meta,A,D,True)
 assert abs(best-val)<1.e-4
 return pick,A,D,val

def solve(n,d,a,out,deadline):
 import shuttle270 as api
 assert n=='P0270-large' and (d['new'],d['buses'],d['stops'],d['trips'])==(P,B,S,K)
 start=np.zeros(H,np.int32);start[::K]=a['current']
 st=a['state'];dist=a['distance'];fast=dist[None,:]/a['fast'][:,None];slow=dist[None,:]/a['slow'][:,None]
 first=np.where(st==0,np.maximum(18.,a['prev_end']+2.4),np.where(st==1,a['previous'],18.+a['remaining']/a['fast']))
 late=np.where(st==2,18.+a['remaining']/a['slow'],first)
 meta=(a['org'],a['dest'],a['size'],a['want'],start,a['capacity'],a['fare'],fast,slow,first,late,st)
 groups=np.arange(len(a['org']));prior=np.r_[np.full(P,-1,np.int64),a['old_bus']*K]
 adjust=.85*(2*a['size'][:P]@a['want']+a['size'][P:]@a['historical'])
 rng=np.random.default_rng(27071)
 order=(a['want']-np.r_[0.,dist.cumsum()][a['org'][:P]]).argsort()
 arrival=a['want']-np.r_[0.,dist.cumsum()][a['org'][:P]]
 proximity=abs(arrival[:,None]-arrival[None,:])+.08*abs(a['org'][:P,None]-a['org'][None,:P])
 neigh=np.argsort(proximity,axis=1)[:,1:301].copy()
 R=Path(__file__).resolve().parent
 files=[R/'shuttle79.npz',R/'inputs31'/n/'shuttle78.npz',R.parent/'runs'/f'{n}_76'/'shuttle78.npz']
 for f in files:
  if f.exists():
   with np.load(f)as init:
    if api.verify(d,a,init)['passed']:prior=init['trip'].copy()
 best=INF
 for it in range(270):
  if time.time()>deadline-8 and it:break
  rounds=4 if not it else 6
  temp=[0.,1.,2.,3.,6.,.75,2.,4.][it%8]
  if prior[0]>=0:
   for cut in rng.permutation(3):
    prior=assign_runs(meta,prior.copy(),int(cut))
  if not it or it%5==0:
   rng.shuffle(order) if prior[0]>=0 else None
   trip,A,D,val=run(meta,prior,order,rounds if not it else 2,71012+it,0.)
  elif it%5 in (1,3):trip,A,D,val=ruin(meta,prior,neigh,796031+it,1400,.75 if it%5==1 else .3)
  else:trip,A,D,val=anneal(meta,prior,neigh,790413+it,[.22,.45,.50,.35,.12,.31,.18][it%7],3400000)
  if val-adjust>=best-1.e-7:continue
  sol=dict(trip=trip,group=groups,active=(np.bincount(trip,minlength=H)>0).astype(int),arrive=A,depart=D,
           pickup=np.r_[A[trip[:P],a['org'][:P]],a['historical']],drop=A[trip,a['dest']],binary_error=np.zeros(1))
  v=api.verify(d,a,sol)
  assert v['passed'] and abs(v['objective']-(val-adjust))<1.e-5,(v,val-adjust)
  best=v['objective'];prior=trip.copy();res=sol
  print('verified',it,best,sol['active'].sum(),flush=True)
  np.savez_compressed(out/'shuttle79.npz',**sol)
 return dict(solution=res)
