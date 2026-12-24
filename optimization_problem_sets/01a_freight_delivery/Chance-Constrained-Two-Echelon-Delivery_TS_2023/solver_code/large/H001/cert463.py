from utils154 import *
import echelon463 as m
from itertools import combinations,permutations
pid='P0463';d,a=load(pid)
C=a['distance'].astype('i8');n=d['customers']
assert m.largest_route(d,a)==5 and d['first_capacity']//d['second_capacity']==3
pats,fares=m.first_patterns(d,a);P=C[n:n+3,n+3]
assert np.all(pats@P<=3*fares)
assert np.all(C==C.T)
D=C[n:n+3,:n]
assert np.all(np.abs(D[:,:,None]-D[:,None,:])<=C[:n,:n])
lb=int(-(-np.min(6*D+P[:,None],axis=0).sum()//15))
def populate():
 pool={}
 for k in range(2,6):
  ix=np.array(list(combinations(range(1,10),k-1)))
  rank=np.argsort(C[:n,:n],axis=1)
  rr=rank[:,np.c_[np.zeros(len(ix),int),ix]].reshape(-1,k)
  rr=np.unique(np.sort(rr,axis=1),axis=0)
  good=(a['demand'][rr].sum(axis=1)<=41).sum(axis=1)>=5;rr=rr[good]
  print('routes',k,len(rr),flush=True)
  if not len(rr):continue
  for h in range(3):
   if k>=3:
    ok=(D[h,rr].mean(axis=1)<=np.min(D[:,rr].mean(axis=2),axis=0)+1400)
    R=rr[ok]
   else:R=rr
   best=np.full(len(R),10**10);z=R.copy()
   for v in permutations(range(k)):
    if v[0]>v[-1]:continue
    path=R[:,v]
    cost=D[h,path[:,0]]+D[h,path[:,-1]]+C[path[:,:-1],path[:,1:]].sum(1)
    good=cost<best;z[good]=path[good];best[good]=cost[good]
   for row,cost in zip(z.tolist(),best.tolist()):
    key=tuple(sorted(row))
    val=3*cost+P[h]
    if key not in pool or val<pool[key][0]:pool[key]=(val,h,row)
 for j in range(n):
  h=int(np.argmin(3*D[:,j]+P))
  pool[(j,)]=(int(3*D[h,j]+P[h]),h,[j])
 return pool
def pack(routes):
 singles=[];arcs=[];starts=[];ends=[];tr=np.zeros(len(pats),int)
 for _,h,path in routes:
  if len(path)==1:singles.append([h,*path])
  else:
   arcs.extend([h,r,t]for r,t in zip(path,path[1:]))
   starts.append([h,path[0]]);ends.append([h,path[-1]])
 for j in range(3):
  count=sum(h==j for _,h,_ in routes);q=count
  while q>0:
   k=min(3,q);tr[np.where(pats[:,j]==k)[0][np.argmin(pats[pats[:,j]==k].sum(1))]]+=1;q-=k
 mat=lambda x,k:np.array(x,dtype='i4').reshape(-1,k).T
 return dict(singletons=mat(singles,2),arcs=mat(arcs,3),starts=mat(starts,2),ends=mat(ends,2),trunks=tr,integrality_error=np.array([0.]))
if '--search' in sys.argv:
 import gurobipy as gp
 pool=populate()
 with gp.Env(empty=True)as env:
  env.setParam('OutputFlag',0);env.start();lp=gp.Model(env=env);lp.Params.Threads=1
  rows=[lp.addConstr(gp.LinExpr()==1)for _ in range(n)];lp.update()
  vs=[lp.addVar(obj=cost,column=gp.Column([1.]*len(key),[rows[v]for v in key]))for key,(cost,h,r)in pool.items()]
  lp.optimize();print('restricted LP',lp.ObjVal/3,flush=True)
  rc=lp.getAttr('RC',vs)
  for v,r,key in zip(vs,rc,pool):
   if r>2800 and len(key)>1:v.UB=0
   v.VType='B'
  lp.Params.TimeLimit=50;lp.Params.MIPGap=.001;lp.Params.MIPFocus=1;lp.Params.Heuristics=.5;lp.Params.NoRelHeurTime=15
  lp.optimize()
  print('solutions',lp.SolCount,flush=True)
  if lp.SolCount:
   sol=pack([r for r,v in zip(pool.values(),vs)if v.X>.5]);print(m.verify(d,a,sol),flush=True);np.savez(dr/'plan463.npz',**sol)
ub=None
if (dr/'plan463.npz').is_file():
 r=m.verify(d,a,dict(np.load(dr/'plan463.npz')));assert r['passed'];ub=r['objective']
save_result(pid,lb,ub,False,'全载干线均摊与双向径向距离，枚举局部可行路线后整数覆盖','所有主线模式按卫星分摊的单次转运费不超过实际成本。二级路线至多五个客户，单点路线按单程收费单独核查。',proof='proof.md')
