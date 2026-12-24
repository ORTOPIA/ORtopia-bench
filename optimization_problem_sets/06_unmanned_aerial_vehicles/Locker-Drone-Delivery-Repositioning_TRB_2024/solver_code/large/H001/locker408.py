from frozen101 import *
import locker_graph408 as M, gurobipy as gp
from scipy import sparse
import networkx as nx
pid='P0408';d,a=load(pid);n=len(a['xy']);tasks=a['tasks'];K,lab=M.components(n,tasks);home=int(lab[0])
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
def sep(i,j,x,mode):
 G=nx.DiGraph();G.add_nodes_from(range(K))
 for p,q,z in zip(lab[i],lab[j],x):
  if p!=q and z>1e-7:
   if G.has_edge(p,q):G[p][q]['capacity']+=z
   else:G.add_edge(p,q,capacity=z)
 seen=nx.descendants(G,home)|{home}
 k=0
 if len(seen)<K:
  for S in nx.weakly_connected_components(G.subgraph(set(G.nodes)-seen)):k+=add(S)
  for S in nx.strongly_connected_components(G):
   if home not in S and not any(q not in S for p in S for q in G.predecessors(p)):k+=add(S)
 if k or mode:return k
 for l in range(K):
  if l!=home:
   w,(_,T)=nx.minimum_cut(G,home,l)
   if w<.999999:k+=add(T)
 return k
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
def run(mip):
 i,j=np.where(allowed);z=len(i);c=np.arange(z)
 cols=np.column_stack((i,j)).ravel()
 W=sparse.csr_matrix((np.tile([1.,-1.],z),(cols,np.repeat(c,2))),shape=(n,z))
 V=sparse.csr_matrix(np.array([np.isin(lab[j],S)&~np.isin(lab[i],S) for S in cuts],dtype='f8'))
 A=sparse.vstack((W,-W,V),format='csc')
 rhs=np.r_[b,-b+a['capacity'],np.full(len(cuts),-1)]
 model=gp.Model(env=env);model.Params.Threads=1;model.Params.Method=1;model.Params.MIPGap=0;model.Params.TimeLimit=60
 X=model.addMVar(z,vtype='I'if mip else'C',obj=C[i,j])
 B=model.addMConstr(A,X,np.r_[np.full(n*2,'<'),np.full(len(cuts),'>')],np.r_[b,-b+a['capacity'],np.ones(len(cuts))])
 model.optimize()
 assert model.SolCount>0
 x=X.X;print('solver',mip,len(cuts),z,model.ObjVal,int((abs(x-x.round())>1e-7).sum()),flush=True)
 if not mip:
  y=B.Pi;pot=y[:n]-y[n:2*n];price=y[2*n:]
  rc=C-pot[:,None]+pot[None,:]
  for s,t in zip(cuts,price):
   if t>0:
    mask=np.isin(lab,s);rc[np.ix_(~mask,mask)]-=t
  if (rc< -1e-7).any():
   allowed[rc< -1e-7]=True
   model.dispose();return None,None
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
 more=sep(i,j,x,mip)
 model.dispose()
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
ub=int(report['objective']);lb=-(-dual[0]//dual[1])
assert ub>=lb
save(pid,d,a,s,dict(lower=lb,upper=ub,proved=lb==ub,dual=dual,empty=legs.tolist()))
