from common import *
import gurobipy as gp
from scipy import sparse
from numba import njit
import airtime71 as mod
pid='P0071';d,a=load(pid)
base=a['base'];W=d['width']+1;n=len(base)//2;H=a['sector_cap'].shape[1];A=len(a['depart_cap'])
assert np.array_equal(a['previous'],np.arange(2*n)[::2]) and np.array_equal(a['next'],np.arange(2*n)[1::2])
offset=base[1::2,0]-base[::2,3]-a['turn'][::2]
cap=np.concatenate([a['depart_cap'],a['arrive_cap'],a['sector_cap']]).ravel()
G=a['ground'];C=a['air']
ports=np.column_stack([a['airports'][:,0],2*A+a['sectors'][:,0],2*A+a['sectors'][:,1],A+a['airports'][:,1]])
starts=ports*H+base
@njit
def shortest(z,base,starts,offset,G,C,scale):
 cost=np.zeros(n,np.int64);tim=np.zeros((n,8),np.int64)
 P=np.zeros(len(z)+1,np.int64);P[1:]=z.cumsum()
 for i in range(n):
  X=np.empty(W,np.int64);prev=X.copy();bt=np.zeros((8,W),np.int64)
  for s in range(8):
   j=2*i+s//4;h=s%4
   best=np.int64(1000000000000000);pick=-1;pr=-1
   for t in range(W):
    xy=starts[j,h]+t
    if h==0:price=z[xy]+(G[j]-C[j])*t*scale
    elif h==3:price=z[xy]+C[j]*t*scale+P[starts[j,h-1]+base[j,h]-base[j,h-1]+t]
    else:
     price=-P[xy]
     if h==2:price+=P[starts[j,h-1]+base[j,h]-base[j,h-1]+t]
    if s==0:X[t]=price;continue
    w=min(W-1,t+offset[i]) if s==4 else t
    while pr<w:
     pr+=1
     if prev[pr]<best:best=prev[pr];pick=pr
    X[t]=best+price;bt[s,t]=pick
   prev=X.copy()
  k=np.argmin(X);cost[i]=X[k]
  for s in range(7,-1,-1):
   tim[i,s]=k;k=bt[s,k]
 return cost,tim
@njit
def matrix(ii,sh,base,starts,G,C):
 cost=np.zeros(len(ii),np.int64);nnz=0
 for k in range(len(ii)):
  for s in (0,1):
   i=2*ii[k]+s;h=4*s
   cost[k]+=G[i]*sh[k,h]+C[i]*(sh[k,h+3]-sh[k,h]);nnz+=2+base[i,3]+sh[k,h+3]-base[i,1]-sh[k,h+1]
 ptr=np.zeros(len(ii)+1,np.int32);ix=np.zeros(nnz,np.int32);m=0
 for k in range(len(ii)):
  for s in (0,1):
   i=2*ii[k]+s;h=4*s
   for j in (0,1,2,3):
    length=1
    if j==1 or j==2:length=base[i,j+1]+sh[k,h+j+1]-base[i,j]-sh[k,h+j]
    for t in range(length):ix[m]=starts[i,j]+sh[k,h+j]+t;m+=1
  ptr[k+1]=m
 return cost,ix,ptr
def cols(ii,sh):
 cost,ix,ptr=matrix(ii,sh,base,starts,G,C)
 M=sparse.csc_matrix((np.ones(len(ix)),ix,ptr),shape=(len(cap),len(ii)))
 return cost,M
def price(z,S):
 v,q=shortest(z,base,starts,offset,G,C,S)
 return v,q,int(v.sum()-cap@z)
if __name__=='__main__':
 S=10**6
 v,q,lb=price(np.zeros_like(cap),S)
 print('zero',lb/S)
 env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
 model=gp.Model(env=env);model.Params.Method=1;model.Params.Threads=1;model.Params.Presolve=0
 sl=model.addMVar(len(cap),obj=1000.)
 c1=model.addMConstr(-sparse.eye(len(cap),format='csr'),sl,'<',cap)
 c2=model.addMConstr(sparse.csr_matrix((n,len(cap))),sl,'=',np.ones(n))
 rows=c1.tolist();pairs=c2.tolist()
 menus=[];ids=[];costs=[];mvars=[]
 ii=np.arange(n)
 for it in range(220):
  sh=q[ii];cost,M=cols(ii,sh)
  menus.append(sh);ids.append(ii);costs.append(cost)
  for k,i in enumerate(ii):
   jj=M.indices[M.indptr[k]:M.indptr[k+1]]
   col=gp.Column([1.]*(1+len(jj)),[pairs[i]]+[rows[x]for x in jj])
   mvars.append(model.addVar(obj=cost[k],column=col))
  model.optimize()
  z=np.maximum(0,np.rint(-c1.Pi*S)).astype('i8');v,q,lb=price(z,S)
  ii=np.flatnonzero(v/S<c2.Pi-1.e-5)
  print(it,len(ii),model.ObjVal,lb/S,len(mvars),flush=True)
  if not len(ii):break
 Q=np.concatenate(menus);I=np.concatenate(ids);K=np.concatenate(costs)
 np.savez_compressed(OUT/'lp71.npz',z=z,S=S,paths=Q,ids=I,rc=np.rint(np.array(model.getAttr('RC',mvars))*S).astype('i8'))
 sl.ub=0;model.setAttr('VType',mvars,['B']*len(mvars));model.Params.Presolve=2;model.Params.OutputFlag=1
 model.Params.MIPGap=0.;model.Params.TimeLimit=120;model.optimize()
 if model.SolCount:
  k=np.flatnonzero(np.asarray(model.getAttr('X',mvars))>.5)
  shifts=Q[k[I[k].argsort()]].reshape(-1,4)
  sol=dict(times=base+shifts);print(mod.verify(d,a,sol));np.savez(OUT/'air71sol.npz',**sol)
