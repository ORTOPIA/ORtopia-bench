"""Solve the locker balance problem with cut and column generation.

Use integer metres for the primal and dual. Replay the resulting flights
and compare the kilometre objective to the exact dual before exporting.
"""
from frozen101 import load, save
import locker_graph408 as M
from scipy import sparse
from scipy.optimize import linprog
from scipy.sparse.csgraph import maximum_flow, breadth_first_order
import numpy as np

d,a,output=load();n=len(a['xy']);tasks=a['tasks'];K,lab=M.components(n,tasks);home=int(lab[0])
r=np.arange(n);C=M.distances(d,a,r[:,None],r[None,:])
ds=np.sum((a['xy'][:,None,:]-a['xy'][None,:,:])**2,axis=2)
assert ((C*n)**2>=ds).all() and (((C-1)*n)**2<ds+np.eye(n)*n*n*2).all()
b=np.bincount(tasks[:,1],minlength=n)-np.bincount(tasks[:,0],minlength=n);b[0]+=2
N=np.arange(n*n);allowed=(C<=69)|(r[:,None]==0)|(r[None,:]==0)
allowed&=C>0
cuts=[];known=set()
def add(S):
 if home in S:S=set(range(K))-set(S)
 u=tuple(sorted(map(int,S)))
 if u and u not in known:
  known.add(u);cuts.append(u);return True
 return False
for l in range(K):
 if l!=home:add([l])
def sep(i,j,x):
 # Round flows down only to propose violated cuts. Test each proposed
 # cut against the original LP vector before adding it.
 if K==1:return 0
 unit=1000000
 values=np.floor(np.clip(x,0.,1.)*unit).astype(np.int64)
 graph=sparse.csr_matrix((values,(lab[i],lab[j])),shape=(K,K))
 graph.setdiag(0)
 graph.eliminate_zeros()
 count=0
 for dest in range(K):
  if dest==home:continue
  flow=maximum_flow(graph,home,dest)
  if flow.flow_value>=unit:continue
  residual=graph-flow.flow
  residual.eliminate_zeros()
  reached=breadth_first_order(residual,home,return_predecessors=False)
  inside=~np.isin(np.arange(K),reached)
  if x[inside[lab[j]] & ~inside[lab[i]]].sum()<1-1e-7:
   count+=add(np.flatnonzero(inside))
 return count

def run(mip):
 i,j=np.where(allowed);z=len(i);c=np.arange(z)
 cols=np.column_stack((i,j)).ravel()
 W=sparse.csr_matrix((np.tile([1.,-1.],z),(cols,np.repeat(c,2))),shape=(n,z))
 V=sparse.csr_matrix(np.array([np.isin(lab[j],S)&~np.isin(lab[i],S) for S in cuts],dtype='f8').reshape(-1,z))
 A=sparse.vstack((W,-W,-V),format='csc')
 rhs=np.r_[b,-b+a['capacity'],np.full(len(cuts),-1)]
 result=linprog(C[i,j],A_ub=A,b_ub=rhs,method='highs',integrality=int(mip),
                options={'mip_rel_gap':0.0})
 if not result.success:
  raise RuntimeError(result.message)
 x=result.x
 if not mip:
  y=result.ineqlin.marginals.copy()
  y[2*n:]*=-1
  pot=y[:n]-y[n:2*n];price=y[2*n:]
  rc=C-pot[:,None]+pot[None,:]
  for s,t in zip(cuts,price):
   if t>0:
    mask=np.isin(lab,s);rc[np.ix_(~mask,mask)]-=t
  if (rc< -1e-7).any():
   allowed[rc< -1e-7]=True
   return None,None
  scale=10**9;yd=np.rint(y*scale).astype('i8')
  yd[:2*n]=np.minimum(yd[:2*n],0);yd[2*n:]=np.maximum(yd[2*n:],0)
  h=yd[:n]-yd[n:2*n]
  check=C*scale-h[:,None]+h[None,:]
  for S,t in zip(cuts,yd[2*n:]):
   if t:
    mask=np.isin(lab,S);check[np.ix_(~mask,mask)]-=t
  scale+=int(max(0,-check.min()))
  assert (check+C*(scale-10**9)>=0).all()
  obj=int(yd@np.r_[b,-b+a['capacity'],np.ones(len(cuts),dtype=int)])
  dual=(obj,scale,yd.tolist(),cuts.copy())
 else:dual=None
 more=sep(i,j,x)
 if more:return None,None
 if np.max(abs(x-np.rint(x)))>1e-6:return dual,None
 nz=x>.5;legs=np.column_stack((i[nz],j[nz],np.rint(x[nz]).astype(int)))
 return dual,legs
for it in range(60):
 dual,legs=run(False)
 if dual is not None:break
assert dual
if legs is None:
 for it in range(40):
  _,legs=run(True)
  if legs is not None:break
assert legs is not None
s=M.schedule(d,a,legs)
report=M.verify(d,a,s);assert report['passed']
ub=round(1000*report['objective']);lb=-(-dual[0]//dual[1])
assert ub>=lb
print("Certified bounds (km)",lb/1000,ub/1000)
save(output,s,ub)
