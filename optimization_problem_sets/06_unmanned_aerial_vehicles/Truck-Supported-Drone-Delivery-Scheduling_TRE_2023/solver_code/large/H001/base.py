"""Optimize P0189 with overlapping sorties across arbitrary truck arcs."""
from pathlib import Path
import numpy as np,time
from numba import njit
from scipy.spatial.distance import cdist

@njit
def price(r,o,L,T,F,due):
 # o[e,h] is the customer flown over road edge e by drone h, or -1 for riding.
 t=0.;obj=0.;a=0.;b=0.;x=-1;y=-1
 for e in range(L):
  u=r[e];v=r[e+1];j=o[e,0];k=o[e,1]
  if j>=0 and j!=x:
   f=F[u,j];a=t+f;obj+=.83*f+1.95*max(0.,a-due[j])
  if k>=0 and k!=y:
   f=F[u,k];b=t+f;obj+=.83*f+1.95*max(0.,b-due[k])
  obj+=1.18*T[u,v];t+=T[u,v]
  if j>=0 and (e+1==L or o[e+1,0]!=j):
   f=F[v,j];t=max(t,a+f);obj+=.83*f
  if k>=0 and (e+1==L or o[e+1,1]!=k):
   f=F[v,k];t=max(t,b+f);obj+=.83*f
  x=j;y=k
 return obj

def tools(n,d,a):
 assert n=='P0189-large'
 N=d['stops']+2;C=d['customers'];road=a['road']
 T=8*(cdist(road,road)+.28*cdist(road,road,'cityblock'))
 F=4.1*cdist(road,a['home'])+.08;due=a['due']
 def decode(z):
  rr=[];oo=[];L=[]
  for k in range(2):
   mask=z['truck']==k;seq=dict(zip(z['tail'][mask],z['head'][mask]));r=[0]
   while r[-1]in seq:r.append(seq.pop(r[-1]))
   assert not seq and r[-1]==N-1 and len(r)==len(set(r))
   o=np.full((N+2,2),-1,np.int32)
   sent=z['send'];got=z['get'];land={int(cid):int(v)+1 for team,h,v,cid in got.T if team==k}
   for team,h,v,cid in sent.T:
    if team!=k:continue
    j=r.index(v);i=r.index(land[cid]);assert i>j and np.all(o[j:i,h]==-1)
    o[j:i,h]=cid
   q=np.zeros(N+2,np.int32);q[:len(r)]=r
   rr.append(q);oo.append(o);L.append(len(r)-1)
  return rr,oo,L
 def encode(rr,oo,L):
  clocks=np.zeros((2,N+C));late=np.zeros((2,C));e=[];ride=[];sent=[];got=[]
  for k in range(2):
   for j in range(L[k]):
    u=rr[k][j];v=rr[k][j+1]
    e.append((k,u,v));t=clocks[k,u];arrive=t+T[u,v]
    for h,c in enumerate(oo[k][j]):
     if c<0:ride.append((k,h,u,v));continue
     if j==0 or oo[k][j-1,h]!=c:
      sent.append((k,h,u,c))
      clocks[k,N+c]=t+F[u,c];late[k,c]=max(0.,t+F[u,c]-due[c])
     if j==L[k]-1 or oo[k][j+1,h]!=c:
      got.append((k,h,v-1,c));arrive=max(arrive,clocks[k,N+c]+F[v,c])
    clocks[k,v]=arrive
  sol=dict(zip(('truck','tail','head'),np.array(e,int).T))
  sol.update(zip(('team','drone','source','target'),np.array(ride,int).reshape(-1,4).T))
  sol.update(send=np.array(sent,int).T,get=np.array(got,int).T,clocks=clocks,late=late,active=np.ones(2),integer_error=np.zeros(1))
  assert np.array_equal(np.sort(sol['send'][3]),np.arange(C)) and np.array_equal(np.sort(sol['get'][3]),np.arange(C))
  return sol
 return decode,encode,T,F,due
