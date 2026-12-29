"""Queue conservation lower bounds and exact finite-seed policy search."""
import json,time,math,sys,random,itertools,collections
from pathlib import Path
import numpy as np
from fractions import Fraction
from collections import deque
def store(fn,d):
 Path(fn).write_text(json.dumps(d,separators=(',',':'),allow_nan=False))
def signals(n,k,clearance):
 # An optimistic superset of legal green opportunities for one junction in
 # one sample block. Distinct incoming edges have distinct phases.
 for row in itertools.product(range(-1,n),repeat=k):
  prev=-1
  for j,x in enumerate(row):
   if x<0:continue
   if prev>=0 and x!=row[prev] and 2*(j-prev)<=clearance:break
   prev=j
  else:yield row
def exp_lower(N,events):
 # q_e(t) = B_e(t-travel)-R_e(t) after step t, with cumulative admissions B
 # and releases R. B(s) >= min(B(s-1)+directDemand(s), capacity+R(s-1)):
 # every origin arrival is admitted or storage has filled. Therefore if
 # r denotes release capacity and s=t-travel, q_e(t) >= max(0,
 # min(q_e(t-1)+D(s), capacity-sum_{s..t-1}r)-r(t)).
 # Relax all earlier releases and reset each block to zero waiting vehicles.
 H=N.interval;assert H%2==0
 A=N.duration//H
 flow=np.zeros((N.duration,N.m),np.int32)
 for t,rows in enumerate(events):
  for rt in rows:flow[t,rt[0]]+=1
 mature=np.zeros_like(flow)
 for e,T in enumerate(N.travel):
  assert N.edges[e]['lanes']==1
  mature[T:,e]=flow[:-T,e]
 mature=mature.reshape(A,H,N.m)
 loss=np.zeros(A,np.int64)
 for count in {len(v)for v in N.ins}:
  roads=np.array([v for v in N.ins if len(v)==count])
  assert all(len(set(N.phase[e]for e in rr))==count for rr in roads)
  assert count<=3
  C=np.asarray(N.capacity)[roads];T=np.asarray(N.travel)[roads]
  seq=np.array(list(signals(count,H//2,N.cp['yellow_duration']+N.cp['all_red_duration'])))
  use=np.zeros((len(seq),H,count),np.int16)
  use[:,::2,:]=seq[:,:,None]==np.arange(count)[None,None,:]
  best=np.full((A,len(roads)),2**28,dtype=np.int32)
  d=mature[:,:,roads]
  for start in range(0,len(seq),16):
   z=use[start:start+16];q=np.zeros((len(z),A,len(roads),count),np.int32)
   for t in range(H):
    # service before this decision window is relaxed to every even tick
    before=(np.maximum(0,T-t))//2
    within=(z[:,None,:t,:]*(np.arange(t)[None,None,:,None]>=t-T[None,:,None,:])).sum(axis=2,dtype=np.int32)
    lim=C-before-within
    q=np.maximum(0,np.minimum(q+d[None,:,t,:,:],lim[:,None,:,:])-z[:,t,None,None,:])
   best=np.minimum(best,q.sum(axis=3).min(axis=0))
  loss+=best.sum(axis=1)
 return loss
class Compact:
 # Independent unit-lane, two-second transit simulator for short horizons.
 # Recheck the final history policy by replay in the full public simulator.
 def __init__(self,N,events,seed,intern):
  self.N=N;self.events=events;self.intern=intern
  assert max(N.travel)==min(N.travel)==2 and N.duration==80 and N.interval==10
  assert all(e['lanes']==1 for e in N.edges)
  self.order=[[(t+v)%N.n for v in range(N.n)]for t in range(N.duration)]
  rng=random.Random(seed+700000)
  self.uniform=[[rng.random()for i in range(N.A)]for j in range(8)]
  self.admissible=list(itertools.product((0,1),repeat=N.A))
 def start(self):
  N=self.N;empty=((),)*N.m
  return (empty,empty,((),()),tuple(i%4 for i in range(N.n)),(0,)*N.n,(-1,)*N.n,(0,)*N.n,(0,)*N.A)
 def keys(self,st):
  N=self.N;q=st[0];prev=st[-1]
  nums=[sum(len(q[e])for e in edges)for edges in N.ins]
  level=lambda q:int(q>5)+int(q>10)
  local=[]
  for i,g in enumerate(N.groups):
   rank=sorted(g['intersections'],key=lambda v:(-nums[v],v))
   a,b=rank[:2]
   local.append((level(sum(nums[v]for v in rank)),a,level(nums[a]),b,level(nums[b]),prev[i]))
  keys=[]
  for i,ns in enumerate(N.neighbors):
   k=(i,tuple(y for j in [i]+ns for y in local[j])+(sum(prev[j] for j in ns),))
   keys.append(self.intern.setdefault(k,len(self.intern)))
  return keys
 def transition(self,x,k,a):
  N=self.N;t0=k*10;q,back,pending,phase,started,until,nxt,prev=x
  q=[deque(r) for r in q];back=[deque(r)for r in back];pending=[list(r) for r in pending]
  phase=list(phase);started=list(started);until=list(until);nxt=list(nxt)
  occ=list(map(len,q));capacity=N.capacity;V=range(N.n);E=range(N.m)
  for y in pending:
   for rt in y:occ[rt[0]]+=1
  choose=lambda it:max(it,key=lambda e:(occ[e]/N.area[e],-e))
  desired=[N.phase[choose(ii)]for ii in N.ins]
  cp=N.cp
  for t in range(t0,t0+10):
   for rt in self.events[t]:back[rt[0]].append(rt)
   later=[]
   for e in E:
    while back[e]and occ[e]<capacity[e]:
     later.append(back[e].popleft());occ[e]+=1
   for rt in pending[0]:q[rt[0]].append(rt)
   pending=[pending[1],later]
   for v in V:
    if until[v]>=0:
     if t<until[v]:continue
     phase[v]=nxt[v];started[v]=t;until[v]=-1
    age=t-started[v];current=phase[v];target=current
    if age>=cp['phase_max_duration']:
     target=N.phase[choose(e for e in N.ins[v]if N.phase[e]!=current)]
    elif age>=cp['phase_min_duration']:
     if a[N.region[v]]==1 and age>=N.case['completed_periodic_green_seconds']:target=(current+1)%4
     elif a[N.region[v]]==0:target=desired[v]
    if target!=current:
     nxt[v]=target;until[v]=t+cp['yellow_duration']+cp['all_red_duration']
   if t%2:continue
   for v in self.order[t]:
    if until[v]>=0:continue
    for e in N.ins[v]:
     if N.phase[e]==phase[v]and q[e]:
      rt=q[e][0]
      if len(rt)>1:
       if occ[rt[1]]>=capacity[rt[1]]:continue
       occ[rt[1]]+=1;later.append(rt[1:])
      q[e].popleft();occ[e]-=1
  return (tuple(map(tuple,q)),tuple(map(tuple,back)),tuple(map(tuple,pending)),tuple(phase),tuple(started),tuple(until),tuple(nxt),a)
 def decision_keys(self,st,trace):
  # A policy may distinguish equal observations after different action
  # histories. Each path may therefore take any actions. Pairing below
  # enforces one rule whenever both observation and history coincide.
  return [(ix,tuple(row[j] for row in trace for j in [i]+self.N.neighbors[i]))
          for i,ix in enumerate(self.keys(st))]
 def branches(self,st,k,intervals,score,trace):
  keys=self.decision_keys(st,trace)
  uni=self.uniform[k]
  for a in self.admissible:
   updated=intervals.copy()
   for idx,u,action in zip(keys,uni,a):
    l,h=updated.get(idx,(0,1))
    if action:l=max(l,u)
    else:h=min(h,u)
    if l>=h:break
    updated[idx]=(l,h)
   else:
    successor=self.transition(st,k,a)
    yield successor,updated,score+sum(map(len,successor[0])),trace+(a,)
 def collect(self,depth,beam,limit,tail):
  lower=0;rows=[];prefix_counts=[0]*8
  # Generate all reachable branches up to depth before restricting width.
  pool=[]
  def visit(st,intervals,score,trace):
   nonlocal lower
   k=len(trace)
   if k==depth:
    v=score+int(tail[k:].sum());lower=min(lower,v)if prefix_counts[k-1]>1 else v
    if k==8: rows.append((score,intervals,trace))
    else:
     import heapq
     key=(-score,prefix_counts[k-1],st,intervals,trace)
     if len(pool)<beam:heapq.heappush(pool,key)
     elif score < -pool[0][0]:heapq.heapreplace(pool,key)
    return
   if k<=3 and time.monotonic()>limit:raise TimeoutError
   for row in self.branches(st,k,intervals,score,trace):
    prefix_counts[k]+=1;visit(*row)
  visit(self.start(),{},0,())
  for k in range(depth,8):
   nextpool=[]
   for neg,_,st,intervals,trace in pool:
    for state,updated,val,newtrace in self.branches(st,k,intervals,-neg,trace):
     prefix_counts[k]+=1
     if k==7:rows.append((val,updated,newtrace))
     else:nextpool.append((-val,prefix_counts[k],state,updated,newtrace))
   nextpool.sort(reverse=True);pool=nextpool[:beam]
  rows.sort(key=lambda x:x[0])
  assert rows and lower<=rows[0][0]
  print('Tree nodes',prefix_counts,'lower',lower,'best',rows[0][0],flush=True)
  return lower,rows,prefix_counts
def pair(lists,deadline):
 # An agent's action probability is a single value for every occurrence
 # of its key in both evaluation episodes. Intersect the threshold ranges.
 best=10**10;winner=None;num=0
 for x,A,tx in lists[0]:
  if x+lists[1][0][0]>=best:break
  for y,B,ty in lists[1]:
   if x+y>=best:break
   num+=1
   if num%4096==0 and time.monotonic()>deadline:return winner,False
   if all(k not in B or max(l,B[k][0])<min(h,B[k][1])for k,(l,h)in A.items()):
    best=x+y;winner=(x+y,(tx,ty),A,B);break
 return winner,True
def save_policy(m,d,N,case,intern,choice,denom,checkdir):
 cost,traces,X,Y=choice
 inverse={v:key for key,v in intern.items()}
 agents=[dict(default=0,rows=[]) for i in range(N.A)]
 for ix in X.keys() | Y.keys():
  idx,history=ix
  i,obs=inverse[idx]
  l=max(X.get(ix,(0,1))[0],Y.get(ix,(0,1))[0])
  h=min(X.get(ix,(0,1))[1],Y.get(ix,(0,1))[1])
  assert l<h
  agents[i]['rows'].append([list(history),list(obs[:-1]),(l+h)/2])
 witness=dict(policy_format='observation_table_v1',
               scenarios=[dict(name=case['name'],agents=agents)])
 sys.path.insert(0,str(checkdir))
 import observation_policy
 check=observation_policy.check(m,d,witness)
 assert check['passed'] and check['objective_recomputed']==cost/denom
 store('candidate.json',witness);store('validation.json',check)

def run(job,src,deadline):
 import solver as m
 d=json.loads(Path(src).read_bytes());config=d['completed_learning'];assert len(d['experimental_scenarios'])==1
 case,=d['experimental_scenarios'];N=m.Network(case)
 seeds=[config['seed']+50000+j for j in range(config['evaluation_episodes'])]
 exact=N.A==2 and N.duration==80
 tiny=N.duration==80 and N.A in (2,4)
 intern={};rows=[];lb=0;detail=[]
 for seed in seeds:
  events=N.demand(seed);tail=exp_lower(N,events)
  rec=dict(seed=seed,per_sample=tail.tolist())
  base=int(tail.sum())
  if tiny:
   try:
    sim=Compact(N,events,seed,intern)
    value,candidates,counts=sim.collect(8 if exact else 4,128,deadline-55,tail)
    assert base<=value
    rec.update(prefix_lower=value,nodes=counts)
    rows.append(candidates);base=value
   except TimeoutError:rec.update(partial=True)
  lb+=base;detail.append(rec)
 denom=len(seeds)*N.A*(N.duration//N.interval)
 method='Fixed-seed queue conservation with finite link-storage and phase clearance at all observations'
 output={}
 if tiny and len(rows)==2:
  method+='; enumerate jointly consistent observation and past-action thresholds through '+('all 8 observations' if exact else '4 observations followed by a candidate beam')
  chosen,complete=pair(rows,deadline-35)
  if chosen:
   cost,traces,X,Y=chosen
   save_policy(m,d,N,case,intern,chosen,denom,job['checkdir'])
   assert cost>=lb
   output.update(upper_bound=str(Fraction(cost,denom)))
   if exact and complete:
    lb=cost;output.update(optimality_scope='registered finite evaluation seeds',full_search=True)
 store('proof.json',dict(details=detail,denominator=denom,lower_numerator=lb,method=method))
 return dict(lower_bound=str(Fraction(lb,denom)),method=method,**output)



if __name__ == '__main__':
 import argparse
 import sys
 p=argparse.ArgumentParser()
 p.add_argument('--instance',required=True)
 p.add_argument('--seconds',type=float,default=3600)
 args=p.parse_args()
 problem=Path(__file__).resolve().parents[2]
 sys.path.insert(0,str(problem/'solver_code'))
 print(json.dumps(run({'checkdir':problem/'feasibility_checker'},args.instance,time.monotonic()+args.seconds)))
