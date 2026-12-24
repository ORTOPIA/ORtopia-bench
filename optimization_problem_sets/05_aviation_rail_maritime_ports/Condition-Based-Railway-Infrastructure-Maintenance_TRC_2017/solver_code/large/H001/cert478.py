from utils154 import *
import railmaint478 as m
from itertools import combinations
from scipy import sparse as sp
pid='P0478';d,a=load(pid);S=d['scenarios'];H=d['control'];n=d['components']
choices=[()]+[(t,) for t in range(H)]+[(s,t)for s,t in combinations(range(H),2) if t-s>=d['spacing']]
assert d['max_renewals']==2
ix=[];z=[];val=[];failure=[]
for h,ts in enumerate(choices):
 x=np.zeros((n,H),dtype='i1');x[:,list(ts)]=1
 _,bad,st=m.evaluate(d,a,x)
 c=(bad.sum(1)<=d['failures']);fees=st.sum((1,2))+S*a['renewal_cost']*len(ts)
 ix.append(np.flatnonzero(c));z.append(x[c]);val.append(fees[c]);failure.append(bad[c])
ix=np.concatenate(ix);z=np.concatenate(z);fees=np.concatenate(val);bad=np.concatenate(failure)
M=np.r_[a['working_time'],a['parts_budget']]
R=np.c_[z*a['labor'][ix,None],z*a['parts'][ix,None]]
print('rows',len(ix),flush=True)
D=10**6
if '--search'in sys.argv:
 import gurobipy as gp
 with gp.Env(empty=True)as env:
  env.setParam('OutputFlag',0);env.start()
  md=gp.Model(env=env);md.Params.Threads=1
  y=md.addMVar(len(ix),lb=0,obj=fees);A=sp.csr_matrix((np.ones(len(ix)),(ix,np.arange(len(ix)))),shape=(n,len(ix)))
  md.addConstr(A@y==1);res=md.addConstr(sp.csr_matrix(R.T)@y<=M)
  md.optimize();print('lp',md.Status,flush=True)
  if md.Status==2:
   prices=np.maximum(0.,-res.Pi);print(md.ObjVal/S,flush=True)
   np.save(dr/'price478.npy',np.rint(prices*D).astype('i8'))
   f=md.addMVar(S,vtype='B');md.addConstr(f.sum()<=d['failures']);y.VType='B'
   md.addConstr(sp.csr_matrix(bad.T.astype(float))@y<=n*f)
   md.Params.TimeLimit=68;md.Params.MIPGap=.001;md.Params.MIPFocus=1;md.Params.Heuristics=.5
   md.optimize()
   if md.SolCount:
    pick=y.X>.5;actions=np.zeros((n,H),'i1');actions[ix[pick]]=z[pick]
    np.save(dr/'actions478.npy',actions)
p=np.load(dr/'price478.npy');assert p.min()>=0 and max(p)<10**11
cost=fees*D+R@p;base=np.full(n,10**15,'i8')
np.minimum.at(base,ix,cost)
assert base.max()<10**13
L=int(base.sum()-M@p)
# For every allowed common failure set select the least-cost permissible column per component.
# If all nominally cheapest choices already satisfy a common mask, this costs nothing.
if np.any(bad.any(1)):
 from numba import njit
 bits=(bad.astype('i8')@(1<<np.arange(S,dtype='i8')))
 order=np.lexsort((cost,ix));starts=np.r_[0,np.cumsum(np.bincount(ix))]
 @njit
 def bound(b,c,starts,parts):
  best=10**17
  for p in parts:
   v=0
   for i in range(len(starts)-1):
    j=starts[i]
    while j<starts[i+1] and (b[j]&~p):j+=1
    if j==starts[i+1]:v=10**17;break
    v+=c[j]
   best=min(v,best)
  return best
 parts=np.array([sum(1<<i for i in ss)for ss in combinations(range(S),d['failures'])])
 B=bound(bits[order],cost[order],starts,parts)
 assert B>=base.sum() and B<10**17
 L=int(B-M@p)
lb=-(-L//D)/S;ub=None
if (dr/'actions478.npy').exists():
 actions=np.load(dr/'actions478.npy')
 _,failed,_=m.evaluate(d,a,actions)
 trace=m.operations(d,a,actions)
 sol=dict(renewal=actions,failed_scenarios=failed.any(0).astype('i1'),operational_trace=np.array(json.dumps(trace,sort_keys=True)))
 r=m.verify(d,a,sol);assert r['passed'];ub=r['objective'];np.savez_compressed(dr/'solution478.npz',**sol)
save_result(pid,lb,ub,lb==ub, '按组件穷举干预日历，再枚举 3276 个联合失败集合','对每个人工和零件预算使用非负价格，整数计算全部联合情景下的最小松弛成本。',proof='proof.md',floor_numerator=L,denominator=S*D)
