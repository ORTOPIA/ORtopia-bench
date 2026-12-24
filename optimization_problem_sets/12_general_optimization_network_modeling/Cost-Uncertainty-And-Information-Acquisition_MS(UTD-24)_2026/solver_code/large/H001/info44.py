from util import *
import information44 as m
import gurobipy as gp
from scipy import sparse
pid='P0044';d,a=load(pid)
A,b,C,B,pick=m.matrices(a);n=len(a['upper']);pairs=n//2
k=d['K'];K=3*pairs;A0=sparse.hstack(C).tocsr()
# 3 families, one pair each. left high choice indicator t.
rows=np.arange(K)
expensive=(np.arange(3*n).reshape(K,2)[rows,a['high'].ravel()])
cheap=2*rows+1-expensive%2
D=sparse.hstack(B).tocsr()
R=D[:,expensive]-D[:,cheap];capa=a['capacity'].ravel()-np.asarray(D[:,cheap].sum(axis=1)).ravel()
assert np.max(abs(R.data-np.rint(R.data)))<1.e-10 and np.all(np.abs(np.rint(R.data))==2)
assert np.all(abs(capa/2-np.rint(capa/2))>1e-5)
R.data=np.rint(R.data)/2;capa=np.floor(capa/2)
assert np.all(R[:len(capa)//2].data==1) and np.all(R[len(capa)//2:].data==-1) and np.all(R.sum(0)==0) and R.nnz==K*2
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
def model():
 t=gp.Model(env=env);t.Params.Threads=1;t.Params.Method=1;t.Params.TimeLimit=80
 return t
# prices chosen from a feasible adversary. Use a few best responses to improve
E=a['edges'];cap=a['pair_cap']
x=a['upper'].copy()
w=np.minimum(1,cap/x[E].sum(1));ratio=np.ones(n)
np.minimum.at(ratio,E[:,0],w);np.minimum.at(ratio,E[:,1],w)
x*=ratio*.99999999
mp=model();v=mp.addMVar(K,ub=1.);cons=mp.addMConstr(R,v,'<',capa)
adv=model();z=adv.addMVar(n);poly=adv.addMConstr(A,z,'<',b);adv.ModelSense=-1
best=np.inf;lb=-np.inf
for t in range(3):
 assert np.max(A@x-b)<1e-10
 p=A0.T@x;dif=p[expensive]-p[cheap];v.Obj=dif;mp.optimize()
 if mp.Status!=2:break
 y=np.maximum(0,-cons.Pi);bd=p[cheap].sum()-y@capa+np.minimum(0,dif+R.T@y).sum()
 if bd>lb:np.savez_compressed('price44.npz',xi=x,y=y);lb=bd
 select=np.where(v.X>.5,expensive,cheap)
 V=np.zeros(3*n);V[select]=1.
 assert (D@V<=a['capacity'].ravel()).all()
 cash=A0@V
 z.Obj=cash;adv.optimize()
 assert adv.Status==2
 prices=np.maximum(0,poly.Pi)
 assert np.max(abs(A.T@prices-cash))<1e-5
 correction=cash-A.T@prices
 prices[:n]+=np.maximum(0,correction);prices[n:2*n]+=np.maximum(0,-correction)
 obj=prices@b
 print('iter',t,bd,obj,flush=True)
 if obj<best:
  best=obj;X,W,Y=V.reshape(3,n);alpha=np.eye(k)[0]
  sol=dict(x=X,w=W,y=np.tile(Y,(k,1)),alpha=alpha,beta=np.zeros(len(prices)),beta_k=alpha[:,None]*prices,gamma=np.zeros((k,n)),products=alpha[:,None,None]*np.array([X,W,Y]))
 x=.75*x+.25*z.X*.99999999
save(pid,d,a,sol,dict(lower=lb-.0001,upper=best+.0001,exact=False,method='Any fixed adversary gives a lower bound via the cheapest complete triple of action families satisfying the rounded bipartite capacities. A feasible static triple repeated in all three policies gives the upper witness via a robust subproblem dual.'))
