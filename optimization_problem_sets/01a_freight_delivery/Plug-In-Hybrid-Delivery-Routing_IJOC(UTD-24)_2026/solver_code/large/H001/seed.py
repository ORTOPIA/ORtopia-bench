import os,sys,json,time,math,hashlib,itertools,warnings
for z in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[z]='1'
import numpy as np
from pathlib import Path as P
from scipy import sparse
from scipy.spatial.distance import cdist
from scipy.optimize import milp,linprog,Bounds,LinearConstraint
warnings.filterwarnings('ignore',message='Unrecognized options.*')
from numba import njit
root=P(__file__).resolve().parents[2] if '__file__' in globals() and __file__!='<stdin>' else P('../..').resolve()
sys.path.insert(0,str(root))
from path31 import network,dp31
from path32d import pool32
base=root/'inputs31/P0182-large'
a=dict(np.load(base/'data.npz'))
d=json.loads((base/'instance.json').read_bytes())
Q,g,q,dep,end,C,_,K=network('P0182-large',d,a)
N=len(g)
D0=json.loads((root/'theory155/seed182_155.json').read_bytes())
S=10**6
P0=np.asarray(D0['prices'],np.int64);sigma=D0['fleet_price']
xy=a['points'];zone=np.minimum(xy//6,3).astype(np.int32)@np.array([4,1])
speed=a['zone_speed'][zone[:,None],zone[None,:]]
dist=cdist(xy,xy);travel=dist/speed
energy=dist*(.65+.27*speed**2)
early=a['earliest'];late=a['latest']
orig=dict(np.load(root/'theory157/new182.npz'));child=dict(zip(orig['origin'],orig['destination']))
def unpack(sol):
 z=[]
 for v in sol['destination'][sol['origin']==0]:
  rt=[]
  while v<=N:rt.append(int(v)-1);v=child[v]
  z.append(rt)
 return z
routes=unpack(orig)
def value(row):
 path=np.r_[0,np.asarray(row)+1,N+1];return energy[path[:-1],path[1:]].sum()
def cost(rows):return sum(value(r)for r in rows)
def catalog(guesses,cuts,rows):
 incidence={};rr=[];cc=[];counts=[]
 from collections import defaultdict
 pair=defaultdict(list)
 for h,idx in enumerate(cuts):
  for tup in itertools.combinations(idx,2):pair[tup].append(h)
 for k,seq in enumerate(rows):
  hit={}
  for e in itertools.combinations(seq,2):
   for h in pair.get(e,()):hit[h]=hit.get(h,0)+1
  for h,t in hit.items():
   rr.append(h);cc.append(k);counts.append(int((1+int(math.sqrt(1+8*t)))//4))
 return sparse.coo_matrix((counts,(rr,cc)),shape=(len(cuts),len(rows))).tocsr()
def matrix(rows,n=N):
 idx=np.fromiter((i for key in rows for i in key),dtype='i4')
 ptr=np.r_[0,np.cumsum([len(key)for key in rows])]
 return sparse.csr_matrix((np.ones(len(idx)),idx,ptr),shape=(len(rows),n)).T.tocsr()
def loadcols(prices,th=.2):
 rev=C.T.copy();order=np.argsort(rev,axis=1).astype('i4')
 x,_=dp31(Q,g,q,end,rev,order,prices);lb=np.minimum.accumulate(x[:,:,0],axis=0)
 start=time.time()
 results,stop,scans=pool32(travel,early,late,g,q,Q,dep,end,C,prices,0,lb,round(th*S),0,3000000,300000)
 print('pool',th,len(results),stop,scans,time.time()-start,flush=True)
 pool={tuple(sorted(row)):(int(dep[row[0]]+end[row[-1]]+sum(C[k,h]for h,k in zip(row,row[1:]))),row)for row in routes}
 for row in results:
  rt=row[1:];rt=rt[rt>=0].tolist();key=tuple(sorted(rt));cost=int(row[0])
  if key not in pool or cost<pool[key][0]:pool[key]=(cost,rt)
 return pool
def run():
 t=time.time();pool=loadcols(P0,.19);keys=list(pool);M=len(keys)
 cuts=[tuple(z[:-1])for z in D0['cuts']]
 A=matrix(keys);B=catalog(None,cuts,keys);c=np.array([pool[k][0]for k in keys])/S
 print('instance',A.shape,B.shape,len(cuts),time.time()-t,flush=True)
 for k in range(3):
  res=linprog(c,A_eq=A,b_eq=np.ones(N),A_ub=B,b_ub=np.ones(len(cuts)),bounds=(0,None),method='highs-ds',options={'threads':1,'time_limit':60.})
  if not res.success:break
  print(k,res.fun,res.x.sum(),np.sum(res.x>.9999),np.sum(res.x>1.e-7),time.time()-t,flush=True)
  p=np.floor(res.eqlin.marginals*S).astype('i8')
  y=np.floor(res.ineqlin.marginals*S).astype('i8')
  print('p shift',np.percentile((p-P0)/S,[0,10,50,90,100]),np.percentile(p/S,[0,100]),flush=True)
  np.savez_compressed('trial.npz',p=p,y=y,cuts=np.array(cuts))
  break
if __name__=='__main__':run()
