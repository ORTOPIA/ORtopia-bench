from utils154 import *
from numba import njit
import fillroutes462 as m
pid='P0462';d,a=load(pid)
k=m.limit(d)[0];n=d['customers'];assert k==4
@njit
def separate(C,y,margin):
 aa=np.empty((n,3),'i8');bb=np.empty((n,3),'i8')
 ai=np.empty((n,3),'i4');bi=np.empty((n,3),'i4')
 for u in range(n):
  for b in range(3):
   a0=10**16;b0=10**16;i0=-1;j0=-1
   for i in range(n):
    if i==u:continue
    zz=C[0,i+1]+C[i+1,u+1]-y[i]
    ww=C[u+1,i+1]+C[i+1,0]-y[i]
    if zz<a0 and (b==0 or i!=ai[u,0])and (b<2 or i!=ai[u,1]):a0=zz;i0=i
    if ww<b0 and (b==0 or i!=bi[u,0])and (b<2 or i!=bi[u,1]):b0=ww;j0=i
   aa[u,b]=a0;ai[u,b]=i0;bb[u,b]=b0;bi[u,b]=j0
 cand=np.full((4*n,4),-1,'i4');v=np.empty(4*n,'i8')
 for j in range(n):
  # singles
  v[j]=C[0,j+1]+C[j+1,0]-y[j];cand[j,0]=j
  # length two
  v[j+n]=C[0,j+1]-y[j]+bb[j,0];cand[j+n,0]=j;cand[j+n,1]=bi[j,0]
  # length three
  v[j+2*n]=10**16
  for t in range(2):
   u=0 if ai[j,t]!=bi[j,0]else 1
   z=aa[j,t]+bb[j,u]-y[j]
   if z<v[j+2*n]:
    v[j+2*n]=z;cand[j+2*n,0]=ai[j,t];cand[j+2*n,1]=j;cand[j+2*n,2]=bi[j,u]
  # length four
  v[j+3*n]=10**16
  for l in range(n):
   if l==j:continue
   core=C[j+1,l+1]-y[j]-y[l]
   if core+aa[j,0]+bb[l,0]>=v[j+3*n]:continue
   for t in range(3):
    if ai[j,t]==l:continue
    u=0
    while bi[l,u]==j or bi[l,u]==ai[j,t]:u+=1
    z=aa[j,t]+bb[l,u]+core
    if z<v[j+3*n]:
     v[j+3*n]=z;cand[j+3*n,0]=ai[j,t];cand[j+3*n,1]=j;cand[j+3*n,2]=l;cand[j+3*n,3]=bi[l,u]
 return cand,v
S=100000
C=a['cost'].astype('i8')
if '--search' in sys.argv:
 import gurobipy as gp
 with gp.Env(empty=True)as env:
  env.setParam('OutputFlag',0);env.start();lp=gp.Model(env=env);lp.Params.Threads=1;lp.Params.Method=0
  rows=[lp.addConstr(gp.LinExpr()==1)for _ in range(n)]
  lp.update()
  def col(t):
   idx=np.array([0]+[i+1 for i in t]+[0])
   cost=int(C[idx[:-1],idx[1:]].sum())
   return lp.addVar(obj=cost,column=gp.Column([1.]*len(t),[rows[v]for v in t]))
  seen={(v,):col((v,))for v in range(n)}
  y=np.rint((C[1:,0]+C[0,1:])*.32*S).astype('i8')
  best=0;st=time.time()
  for jj in range(150):
   v,z=separate(C*S,y,0)
   lower=(y.sum()+n*min(0,min(int(z[h*n:(h+1)*n].min())//(h+1)for h in range(4))))/S
   if lower>best:
    np.save(dr/'dual462.npy',y)
    best=lower
   for t in v[z<0].tolist():
    s=tuple(i for i in t if i>=0)
    if s not in seen:seen[s]=col(s)
   if not np.any(z<0):break
   lp.optimize();val=lp.ObjVal
   yy=np.rint(np.array(lp.getAttr('Pi',rows))*S).astype('i8')
   if jj%3==0:print(jj,len(seen),val,best,time.time()-st,flush=True)
   if val-best<1:break
   y=np.rint(y*.40+yy*.60).astype('i8')
   if time.time()-st>125:break
  lp.Params.TimeLimit=40;lp.Params.MIPGap=.0002;lp.Params.Method=-1
  for var in seen.values():var.VType='B'
  lp.optimize()
  if lp.SolCount:
   paths=[s for s,var in seen.items()if var.X>.5]
   tail=np.concatenate([[0]+[u+1 for u in t]for t in paths])
   head=np.concatenate([[u+1 for u in t]+[0]for t in paths])
   print('sol',m.verify(d,a,dict(tail=tail,head=head)),flush=True)
   np.savez(dr/'plan462.npz',tail=tail,head=head)
y=np.load(dr/'dual462.npy');assert abs(y).max()<10**13
_,z=separate(C*S,y,0)
offset=min(0,min(int(z[h*n:(h+1)*n].min())//(h+1)for h in range(4)))
y+=offset
assert separate(C*S,y,0)[1].min()>=0
lb=-(-int(y.sum())//S);ub=None
if (dr/'plan462.npz').exists():
 sol=m.verify(d,a,dict(np.load(dr/'plan462.npz')));assert sol['passed']
 ub=sol['objective']
save_result(pid,lb,ub,lb==ub,'至多四站的全部有向简单路径对偶分离，整数刻度验算','首尾候选各保留成本最小的三个点，避免任意中间站及同客户重复。所有至多四站的路径均已严格覆盖。',offset=offset,scale=S,proof='proof.md')
