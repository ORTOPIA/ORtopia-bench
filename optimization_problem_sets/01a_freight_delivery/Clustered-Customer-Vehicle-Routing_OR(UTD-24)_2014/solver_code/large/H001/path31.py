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
 if n=='P0048-large':
  g=a['group'].astype(np.int32);N=len(g)
  cap=np.bincount(g,weights=a['demand']).astype(np.int64)
  assert np.all(np.bincount(g)>=2)and np.all(np.bincount(g)<=3)
  xy=a['xy'];dist=encode(cdist(xy,xy));b=encode(np.linalg.norm(xy-a['depot'],axis=1))
  A=np.full((N,N),INF,dtype=np.int64);dep=np.full(N,INF,dtype=np.int64)
  base=np.full(len(cap),INF,dtype=np.int64)
  for k in range(len(cap)):
   ids=np.flatnonzero(g==k)
   for v in ids:
    for w in ids:
     if w==v:continue
     seq=[v,*[x for x in ids if x!=v and x!=w],w]
     inside=sum(int(dist[i,j])for i,j in zip(seq,seq[1:]))
     base[k]=min(base[k],inside)
     dep[w]=min(dep[w],b[v]+inside)
     np.minimum(A[w],dist[v]+inside,out=A[w])
    A[w,ids]=INF
  rad=np.full(len(cap),INF,dtype=np.int64)
  np.minimum.at(rad,g,b)
  prices=base+2*rad*cap/Q
  return Q,g,cap,dep,b,A,prices,int(d['vehicles'])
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



