"""Build a policy on the arrival tree. At every node earlier decisions are
fixed, future actions are tentative and are reoptimized at the next epoch.
A depth-1 lookahead option models both possible next arrivals, with the same
pre-observation decisions. The assigned cost is recomputed on all 256 leaves.
"""
import time
import numpy as np
from ortools.sat.python import cp_model as cp
import kitchen461 as kitchen


def pairs(a,ids):
 for i in ids:
  out=int(a['outward'][i]);fi=int(a['freshness'][a['food'][i]])
  yield i,-1,(out+int(a['inward'][i])+7)//8,((i,0,(fi-out)//8),)
  for j in ids:
   if i==j:continue
   extra=int(kitchen.geometry(a,i,j));fj=int(a['freshness'][a['food'][j]])
   if fj<out+extra:continue
   yield i,j,(out+extra+int(a['inward'][j])+7)//8,((i,0,(fi-out)//8),(j,extra,(fj-out-extra)//8))
def facts(d,a):
 m=d['horizon'];p=a['prep'];r=a['release']//8+1
 return m,p,r,a['release']+d['promise_ticks']


def node(d,a,start,stop,ids,parent,kids,budget,bias=0):
 M,p,r,due=facts(d,a)
 p=p.tolist();r=r.tolist();due=due.tolist();f=a['food'].tolist()
 prev,routes=parent
 fixed={i:v for i,v in prev.items() if v<start}
 sent={ij:v for ij,v in routes.items() if v<start}
 gone={i for ij in sent for i in ij if i>=0}
 ids=[i for i in ids if i not in gone]
 m=cp.CpModel()
 scenarios=[];cost=[]
 for kid,w in kids:
  todo=ids+([kid]if kid is not None else [])
  cook=[[] for _ in range(3)]
  cars=[];pr={};dep={};b={};used={i:[]for i in todo};inc={i:[]for i in todo}
  for (i,j),t in sent.items():
   travel=int(a['outward'][i]+a['inward'][j if j>=0 else i]+(kitchen.geometry(a,i,j)if j>=0 else 0))
   length=(travel+7)//8
   if t+length>start:cars.append(m.new_fixed_size_interval_var(t,length,''))
  for i in todo:
   now=stop if i==kid else start
   lo=fixed.get(i,max(now,r[i]));hi=fixed.get(i,M-p[i])
   x=pr[i]=m.new_int_var(lo,hi,'')
   y=dep[i]=m.new_int_var(max(now,lo+p[i]),M,'')
   cook[f[i]].append(m.new_fixed_size_interval_var(x,p[i],''))
   m.add(y>=x+p[i])
   if i in prev:m.add_hint(x,prev[i])
  for i,j,dur,members in pairs(a,todo):
   v=b[i,j]=m.new_bool_var('')
   m.add_hint(v,int((i,j)in routes))
   if (i,j)in routes:
    for k,_,_ in members:m.add_hint(dep[k],routes[i,j])
   if j>=0:
    m.add(dep[i]==dep[j]).only_enforce_if(v)
   m.add(dep[i]<=M-dur).only_enforce_if(v)
   cars.append(m.new_optional_fixed_size_interval_var(dep[i],dur,v,''))
   for k,extra,back in members:
    used[k].append(v);m.add(dep[k]<=pr[k]+p[k]+back).only_enforce_if(v)
    if extra:inc[k].append(int(extra)*v)
   cost.append(w*bias*dur*v)
  for i in todo:
   m.add_exactly_one(used[i])
   late=m.new_int_var(0,8*M+100,'')
   m.add(late>=8*dep[i]+sum(inc[i])-due[i])
   cost.append(w*(late*80+dep[i]+pr[i]))
  for v in cook:m.add_no_overlap(v)
  m.add_cumulative(cars,[1]*len(cars),4)
  scenarios.append((pr,dep,b))
 if len(scenarios)>1:
  a0,z0,u0=scenarios[0]
  for i in ids:
   for typ,x in enumerate((a0[i],z0[i])):
    b0=m.new_bool_var('')
    m.add(x<stop).only_enforce_if(b0);m.add(x>=stop).only_enforce_if(b0.Not())
    for sc in scenarios[1:]:
     y=sc[typ][i]
     m.add(x==y).only_enforce_if(b0);m.add(y>=stop).only_enforce_if(b0.Not())
     if typ:
      for ij in u0:
       if ij[0]==i and ij[1]in ids+[-1]:m.add(u0[ij]==sc[2][ij]).only_enforce_if(b0)
 solver=cp.CpSolver()
 solver.parameters.num_search_workers=1
 solver.parameters.max_time_in_seconds=budget
 solver.parameters.random_seed=14
 solver.parameters.cp_model_probing_level=1
 m.minimize(sum(cost))
 status=solver.solve(m)
 if status==cp.MODEL_INVALID:raise ValueError(m.validate())
 if status not in (cp.OPTIMAL,cp.FEASIBLE):return []
 return [({**fixed,**{i:solver.value(x)for i,x in pr.items()}},{**sent,**{ij:solver.value(dep[ij[0]])for ij,x in bb.items()if solver.value(x)}})for pr,dep,bb in scenarios]
def run(d,a,deadline,depth=0,bias=0):
 paths,orders=kitchen.histories(d);first=len(paths)//2
 mass=[0]*first+a['leaf_mass'].tolist()
 for i in range(first-1,-1,-1):mass[i]=mass[2*i+1]+mass[2*i+2]
 plans={0:({},{})};prep=[];disp=[]
 for i,path in enumerate(paths):
  if time.time()>deadline-8:return
  h=len(path)-1;lo=int(a['epoch'][h]);hi=int(a['epoch'][h+1])if i<first else d['horizon']+1
  kids=[(orders[q][-1],mass[q])for q in (2*i+1,2*i+2)] if h<depth and i<first else [(None,1)]
  b=(1.6 if h<=3 else .26 if h<=5 else .1)*(2 if len(kids)==2 else 1)
  xx=node(d,a,lo,hi,orders[i],plans[i],kids,b,bias if i<first else 0)
  if not xx and len(kids)==2:xx=node(d,a,lo,hi,orders[i],plans[i],[(None,1)],1,bias)
  if not xx:
   xx=node(d,a,lo,hi,orders[i],plans[i],[(None,1)],3,0)
   if not xx:
    return
  pr,ds=xx[0]
  prep.extend([i,t,k]for k,t in pr.items() if lo<=t<hi)
  disp.extend([i,t,j,k]for (j,k),t in ds.items() if lo<=t<hi)
  if i<first:plans[i*2+1]=xx[0];plans[i*2+2]=xx[-1]
 sol=dict(prep=np.array(prep,dtype=int),dispatch=np.array(disp,dtype=int))
 v=kitchen.verify(d,a,sol)
 assert v['passed'],v
 return v['objective'],sol


def solve(d,a,deadline):
 best=1e9
 for depth,bias in [(0,0),(5,3),(8,0),(8,12),(3,18)]:
  v=run(d,a,deadline,depth,bias)
  if v and v[0]<best:
   best,y=v
  if time.time()>deadline-20:break
 assert best<1e9
 return y
