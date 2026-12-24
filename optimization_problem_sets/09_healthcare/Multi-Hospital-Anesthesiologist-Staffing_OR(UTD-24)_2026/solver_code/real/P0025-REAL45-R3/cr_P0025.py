from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

N=len(x['people']);S=len(x['center']);T=range(S);I=range(N)
D=np.frombuffer(gzip.decompress((CASE/'demand-vectors.u8.gz').read_bytes()),dtype=np.uint8).reshape(-1,S)
V=(D.astype(np.int32)-np.array(x['center'],np.int32))*x['slope']
L=V+np.array(x['lower_at_center'],np.int32);U=V+np.array(x['upper_at_center'],np.int32)
u=x['costs']['unused']*100; e=x['costs']['called']*100-u; O=x['costs']['overtime'];A=x['costs']['idle'];step=x['shift']
assert (L>=0).all() and (U>=L).all() and all(p['available']for p in x['people'])
def loss(H):return np.maximum(O*(U-H),A*(H-L))
def check(h,r):
 H=np.broadcast_to(np.int32(h)*step,L.shape).copy();b=loss(H)
 calls=np.full((len(D),r),-1,np.int8);a=np.arange(len(D))
 for k in range(r):
  nxt=loss(H+step);g=b-nxt;loc=g.argmax(axis=1);w=g[a,loc]>e
  if not w.any():break
  i=a[w];s=loc[w];H[i,s]+=step;b[i,s]=nxt[i,s];calls[i,k]=s
 v=b.sum(axis=1)+u*r+e*(calls>=0).sum(axis=1)
 return v,calls
def realize(h,r):
 import scipy.optimize as opt
 dest=[s for s in T for _ in range(h[s])]+[-2]*r
 tail={j for i,j in x['priority_pairs']}
 c=np.array([[int(i in tail if s==-2 else s not in x['people'][i]['regular_sites'])for i in I]for s in dest])
 a,b=opt.linear_sum_assignment(c)
 if c[a,b].sum()>0:return
 y=[-1]*N;p=[0]*N
 for j,i in zip(a,b):
  if dest[j]==-2:p[i]=1
  else:y[i]=dest[j]
 return y,p
def store(h,r,low):
 v,c=check(h,r);best=int(v.max());ass=realize(h,r)
 if ass:
  y,p=ass
  ids=np.flatnonzero(p).tolist()
  save('min',best/100,dict(regular=y,reserve=p,calls=dict(encoding='Demand file row order. Each row gives the site per person in columns, zero-based. Missing columns and unused calls equal -1.',columns=ids,rows=c),unit='USD'),low/100,low==best,'Integer scenario generation + full person matching and exact convex call recourse',dict(demands=len(v),worst_index=int(v.argmax()),worst_cents=best,counts=h,reserve_total=r,senior_only=True))
 return v,ass
m=model();m.Params.OutputFlag=0
h=m.addVars(T,vtype='I',ub=N);r=m.addVar(vtype='I',ub=N);w=m.addVar()
m.addConstr(h.sum()+r<=N);m.setObjective(w)
used=set()
def add(j):
 if j in used:return
 used.add(j)
 q=m.addVars(T,vtype='I');b=m.addVars(T);m.addConstr(q.sum()<=r)
 for s in T:
  H=step*(h[s]+q[s])
  m.addConstr(b[s]>=O*(int(U[j,s])-H))
  m.addConstr(b[s]>=A*(H-int(L[j,s])))
 m.addConstr(w>=b.sum()+e*q.sum()+u*r)
v,_=store(x['center'],0,0)
add(int(v.argmax()));add(int(v.argmin()))
for s in T:
 add(int(D[:,s].argmin()));add(int(D[:,s].argmax()))
low=0
while left()>12:
 m.Params.TimeLimit=max(.1,min(120,left()-10));m.optimize()
 if not m.SolCount:break
 H=[round(h[s].X)for s in T];R=round(r.X)
 low=max(low,math.ceil(m.ObjBound-1e-3));print('master',len(used),low,H,R,flush=True)
 v,ok=store(H,R,low)
 if low>=v.max() and ok:break
 if v.max()<=m.ObjVal+.01:
  if not ok:print('matching needs paired supplement');break
  continue
 z=np.argsort(-v);new=[int(z[0])]
 for j in z[1:100]:
  if v[j]<=m.ObjVal+.01:break
  if min(np.count_nonzero(D[j]!=D[t])for t in new)>=2:new.append(int(j))
  if len(new)==6:break
 for j in new:add(j)

