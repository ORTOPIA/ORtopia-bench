from pathlib import Path
import os,time,hashlib,json,math
for k in ('NUMBA_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from numba import njit
B=Path(__file__).resolve().parent
src=B.parents[1]/'inputs31/P0160-large';n=201
def costs(folder):
 sha=lambda v:hashlib.sha256(v.read_bytes()).hexdigest()
 assert [sha(folder/k) for k in ['instance.json','data.npz']]==['84be937232b2760a6c686da320f40bd73ee6fbd64a0f8383295d4236ff93c093','b56d6699b02beca224249676f19d80bc0c28feb23321938396c9bb171c50d3f4']
 a=dict(np.load(folder/'data.npz',allow_pickle=False));xy=a['xy']
 delta=xy[:,None]-xy[None,:]
 dist=np.linalg.norm(delta,axis=2)*(1+.035*np.abs(np.sin(.13*(xy[:,0,None]+xy[None,:,1]))))
 terrain=.06*(1+np.sin(.20*xy[:,0,None]-.16*xy[None,:,1]))
 early=dist*(1+terrain)
 late=dist*(1.11+terrain+.03*np.cos(.1*delta[:,:,0]))
 assert (late>=early).all()
 # Public detour always departs late. Any customer whose radial travel alone
 # reaches the shift must depart late, even when earlier legs run at maximum speed.
 minutes=np.linalg.norm(xy,axis=1)
 assert minutes[202]>12 and (xy[0]==xy[-1]).all()
 rows=[]
 for s in range(4):
  ee=np.where((minutes+s>11.500001)[:,None],late,early)
  g=np.minimum(ee,ee[:,202:203]+ee[202])
  rows.append(g[:n+1,:n+1].copy())
 return a,np.array(rows)
@njit(cache=True)
def routes(D,Q,cap,pi):
 # End at i, carrying initial demand q, two paths with distinct penultimate node.
 lim=len(Q)
 F=np.full((cap+1,lim,2),10**12,np.int64)
 pred=np.full((cap+1,lim,2),-1,np.int32)
 which=np.zeros((cap+1,lim,2),np.int8)
 scores=np.full(lim,10**12,np.int64)
 endload=np.zeros(lim,np.int32)
 for q in range(1,cap+1):
  for i in range(1,lim):
   h=q-Q[i]
   if h<0:continue
   if h==0:
    F[q,i,0]=D[i,0]-pi[i];pred[q,i,0]=0
   else:
    first,second=10**12,10**12
    x,y=-1,-1;fx,fy=0,0
    for j in range(1,lim):
     if j==i:continue
     z=1 if pred[h,j,0]==i else 0
     if pred[h,j,z]<0:continue
     value=F[h,j,z]+D[i,j]-pi[i]
     if value<first:
      second,y,fy=first,x,fx
      first,x,fx=value,j,z
     elif value<second:
      second,y,fy=value,j,z
    F[q,i,0]=first;F[q,i,1]=second
    pred[q,i,0]=x;pred[q,i,1]=y
    which[q,i,0]=fx;which[q,i,1]=fy
   if pred[q,i,0]>=0 and F[q,i,0]+D[0,i]<scores[i]:
    scores[i]=F[q,i,0]+D[0,i];endload[i]=q
 paths=np.zeros((lim,cap+1),np.int32)
 for i in range(1,lim):
  q=endload[i];j=i;k=0;m=0
  while j>0:
   paths[i,m]=j
   m+=1
   j,k,q=pred[q,j,k],which[q,j,k],q-Q[j]
  assert q==0
 return scores,paths
def rate(G,st,eff):
 return np.ascontiguousarray(np.floor((G[st]*eff-1.e-8)*1e6).astype(np.int64).T)
def price(A,G,pi,group):
 Q=A['demand'][:n+1]
 pay=A['payload'];eff=A['efficiency']
 for v,ids in enumerate(group):
  s=int(min(A['start'][ids]));e=float(min(eff[ids]));h=int(max(pay[ids]))
  C=rate(G,s,e)
  m,paths=routes(C,Q,h,pi)
  yield min(0,int(m.min())),m,paths
def verify(directory,field):
 a,G=costs(directory);vec=np.load(field,allow_pickle=False);pi=vec['pi']
 assert pi.shape==(202,) and pi[0]==0 and pi.dtype==np.int64 and max(abs(pi))<200000000
 fees=[v for v,m,q in price(a,G,pi,[[x]for x in range(34)])]
 bound=int(pi.sum())+sum(fees)
 return dict(total=bound,scale=1000000,lower=bound/1e6,fees=fees,columns=34*201)
