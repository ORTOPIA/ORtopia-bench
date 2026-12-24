"""Exact integer q-route pricing on every cumulative load, at each possible endpoint.
Path relaxation forbids immediate two-cycles but allows longer repeated visits.
Route generation, LP dual fitting and stabilization affect prices only.
No objective of a restricted master is used as a global lower bound.
"""
from pathlib import Path
import numpy as np, json, time, math
from scipy.optimize import linprog
from scipy.spatial.distance import cdist
from scipy import sparse
from numba import njit
SCALE=10**6
INF=10**15

def encode(v):return np.floor(SCALE*v).astype(np.int64)-1

def network(n,d,a):
 Q=d['capacity']
 assert n=='P0182-large'
 xy=a['points'];speed=a['zone_speed']
 zone=np.minimum(xy//6,3).astype(np.int32)@np.array([4,1])
 dist=cdist(xy,xy);speed=speed[zone[:,None],zone[None,:]]
 power=encode(dist*(.65+.27*speed**2))
 power[a['earliest'][:,None]+dist/speed>a['latest'][None,:]+1.e-4]=INF
 np.fill_diagonal(power,INF)
 dep=power[0,1:-1].copy();b=power[1:-1,-1].copy()
 A=power[1:-1,1:-1].T.copy();cap=a['q'].astype(np.int64);g=np.arange(len(cap),dtype=np.int32)
 prices=(dep+b)*cap/Q
 return Q,g,cap,dep,b,A,prices,int(d['fleet'])

@njit
def dp31(Q,g,load,start,C,order,p):
 N=len(g);cost=np.full((Q+1,N,2),INF,dtype=np.int64)
 back=np.full((Q+1,N,2),-1,dtype=np.int32)
 mins=np.full(Q+1,INF,dtype=np.int64)
 for k in range(1,Q+1):
  for v in range(N):
   h=g[v];u=k-load[h]
   if u<0:continue
   if u==0:
    if start[v]<INF:cost[k,v,0]=start[v]-p[h]
   elif mins[u]<INF:
    best=INF;other=INF;first=-1;second=-1;fg=-1
    for j in range(N):
     w=order[v,j];dist=C[v,w]
     if dist>=INF or (other<INF and dist+mins[u]>=other):break
     t=back[u,w,0];rank=1 if t>=0 and g[t//2]==h else 0
     val=cost[u,w,rank]
     if val>=INF:continue
     x=dist+val
     if x<best:
      if fg!=g[w]:other=best;second=first
      first=w*2+rank;fg=g[w];best=x
     elif g[w]!=fg and x<other:
      other=x;second=w*2+rank
    if best<INF:cost[k,v,0]=best-p[h];back[k,v,0]=first
    if other<INF:cost[k,v,1]=other-p[h];back[k,v,1]=second
   mins[k]=min(mins[k],cost[k,v,0])
 return cost,back

@njit
def combine31(Q,g,load,p,x,y,px,py):
 # Record the best through-path reduced cost for each (cluster, total load).
 N=len(load)
 r=np.full((N,Q+1),INF,dtype=np.int64)
 arc=np.full((N,Q+1,3),-1,dtype=np.int32)
 for v in range(len(g)):
  h=g[v];w=load[h]
  for a in range(w,Q+1):
   if x[a,v,0]>=INF:continue
   for b in range(w,Q-a+w+1):
    i=px[a,v,0];j=py[b,v,0]
    if y[b,v,0]>=INF:continue
    v0=x[a,v,0]+y[b,v,0];choice=0
    if i>=0 and j>=0 and g[i//2]==g[j//2]:
     v0=INF
     if x[a,v,1]<INF:v0=x[a,v,1]+y[b,v,0];choice=1
     if y[b,v,1]<INF and x[a,v,0]+y[b,v,1]<v0:v0=x[a,v,0]+y[b,v,1];choice=2
     if v0==INF:continue
    v0+=p[h];k=a+b-w
    if v0<r[h,k]:
     r[h,k]=v0;arc[h,k,0]=v;arc[h,k,1]=a;arc[h,k,2]=choice
 return r,arc

def solve(n,d,a,out,deadline):
 Q,g,load,start,end,C,p0,K=network(n,d,a)
 N=len(load);T=int(load.sum());exact=False
 assert np.all(load>0)and load.max()<=Q and max(Q,N)<10000
 backcost=C.T.copy()
 o=np.argsort(C,axis=1).astype(np.int32);ob=np.argsort(backcost,axis=1).astype(np.int32)
 best=-INF;bestp=None;cols={};it=0
 def trace(v,b,px,rank):
  out=[]
  while True:
   k=px[b,v,rank];b-=load[g[v]]
   if k<0:assert b==0;return out
   v,rank=divmod(int(k),2);out.append(int(g[v]))
 def price(p,s):
  nonlocal best,bestp
  p=np.rint(p).astype(np.int64);s=int(round(s))
  assert np.max(np.abs(p))<10**10 and abs(s)<10**10 and (exact or s<=0)
  x,px=dp31(Q,g,load,start,C,o,p)
  y,py=dp31(Q,g,load,end,backcost,ob,p)
  r,arc=combine31(Q,g,load,p,x,y,px,py)
  # For a route R, the through-route minimum for each served i at its
  # total load k cannot exceed cost(R)-sum_R p. Split the deficit among
  # customers in proportion to load, rounding every customer DOWN.
  den=np.arange(1,Q+1,dtype=np.int64)
  offset=np.floor_divide((r[:,1:]-s)*load[:,None],den)
  ids=np.argmin(offset,axis=1)+1
  adj=offset[np.arange(N),ids-1]
  assert np.max(abs(adj))<10**12
  bound=int((p+adj).sum())+K*s
  # Independent alternative: every path has cost-p(R)>=min_r r.
  assert r.min()==min(int((x[k,:,0]+end).min())for k in range(1,Q+1))
  z=int(r.min());bound=max(bound,int(p.sum())+(K if exact or z<0 else math.ceil(T/Q))*z)
  if bound>best:
   best=bound;bestp=(p.copy(),s)
   temp=Path(out)/'route31.tmp'
   cert=dict(problem=n,Q=Q,fleet=K,scale=SCALE,prices=p.tolist(),fixed=s,
             through=r.tolist(),lower_numerator=best,iteration=it)
   temp.write_text(json.dumps(cert));temp.replace(Path(out)/'route31.json')
   print('all-load certified bound',best/SCALE,'round',it,'routes',len(cols),flush=True)
  # One violated path through each customer plus near-minimum alternatives.
  def add(h,k):
   v,f,mark=map(int,arc[h,k]);assert v>=0
   col=trace(v,f,px,int(mark==1))+[h]+trace(v,k-f+load[h],py,int(mark==2))
   key=tuple(sorted(col));cost=int(r[h,k])+sum(int(p[i])for i in col)
   cols[key]=min(cost,cols.get(key,INF))
  for h,k in enumerate(ids):add(h,int(k))
  return adj
 p=p0.copy();s=0
 damp=.70;stall=0
 while it<380 and (it==0 or time.time()<deadline-32):
  old=best;adj=price(p,s);it+=1
  if it==1 and np.max(abs(adj))<=2:break
  if old>=best:stall+=1
  else:stall=0
  if time.time()>deadline-34 or stall>48:break
  if it<=3:
   p=np.round(p+adj*.83);continue
  # Restricted route LP is only a price suggestion. Its objective has no
  # certificate status. Price constraints of the entire graph are recomputed.
  J=len(cols);inds=np.fromiter((i for key in cols for i in (*key,N)),dtype='i4')
  ptr=np.r_[0,np.cumsum([len(key)+1 for key in cols])]
  mat=sparse.csr_matrix((np.ones(len(inds)),inds,ptr),shape=(J,N+1))
  weights=np.r_[np.ones(N),K]
  radius=5.0 if it<9 else (18.0 if it<30 else 90.)
  lower=p0/SCALE-radius;upper=p0/SCALE+radius
  res=linprog(-weights,A_ub=mat,b_ub=np.array(list(cols.values()))/SCALE,
              bounds=np.c_[np.r_[lower,-radius],np.r_[upper,radius if exact else 0.]],
              method='highs-ds',options={'presolve':False,'time_limit':min(90.,max(.5,deadline-time.time()-27))})
  if not res.success:break
  w=.47 if it<=15 else .72
  t=res.x*SCALE
  if np.max(abs(t[:-1]-p))<.25 and abs(t[-1]-s)<.25:break
  p=(1-w)*p+w*t[:-1];s=(1-w)*s+w*t[-1]
 assert best>-INF
 return dict(bound=(best-1)/SCALE,method='Full capacity two-cycle-free route relaxation with integer client and fleet prices, rechecked over all endpoints')

