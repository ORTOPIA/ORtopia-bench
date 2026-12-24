"""Truncated depth of actual resource precedence paths. Additional valid lag for resource chains.

For a fixed complete feasible schedule label each job as having no incoming
precedence, maximum path length one or maximum path length at least two. An operation that has an incoming arc
starts after a predecessor processing time plus the earliest eligible staff
start, in each scenario. No two operations with a shared room or staff can
both be first. If a first operation is assigned to a resource it precedes
every other assigned operation. If there is no first operation on a resource,
all its work starts after the common lag. This representation is a relaxation:
some assignments and indicators need not admit an actual schedule. The loss
for each resource is evaluated only at lower bounds, never summed over
overlapping groups of costs. CVaR is bounded using a common feasible law.
"""
from pathlib import Path
import numpy as np,math

def decompose(factors):
 chain=[]
 while any(ids for ids,table in factors):
  nodes=sorted({i for ids,t in factors for i in ids})
  def clique(i):return sorted({j for ids,t in factors if i in ids for j in ids})
  i=min(nodes,key=lambda p:len(clique(p)));scope=clique(i);assert len(scope)<=8
  orig=[(ids,t)for ids,t in factors if i in ids]
  arrays=[t.reshape(tuple(12 if k in ids else 1 for k in scope)) for ids,t in orig]
  factors=[(ids,t)for ids,t in factors if i not in ids]
  key=scope.index(i);scope.remove(i)
  best=np.full((12,)*len(scope),np.inf)
  for val in range(12):
   at=np.zeros_like(best)
   for arr in arrays:at+=arr[(slice(None),)*key+(val,)]
   np.minimum(at,best,out=best)
  factors.append((scope,best))
  chain.append((i,scope,best,orig))
 return sum(float(t)for ids,t in factors),chain[::-1]
def branches(chain,n,cut,baseline):
 order=np.full(n,-1,dtype=int);counts=np.zeros(n+1,dtype='i8')
 def recurse(at,cost):
  counts[at]+=1
  if at==n:
   yield order.copy(),cost
   if counts[at]%250000==0:print('leaves',counts[at],counts.sum(),flush=True)
   return
  i,scope,best,orig=chain[at]
  b=best[tuple(order[j]for j in scope)]
  assert np.isfinite(b)
  by=cost-b
  for ids,t in orig:by=by+t[tuple(slice(None)if j==i else order[j] for j in ids)]
  for u in np.flatnonzero(by<cut):
   order[i]=u
   yield from recurse(at+1,by[u])
  order[i]=-1
 yield from recurse(0,baseline)
 print('counts',counts,flush=True)

def factors_for(n,d,a,out,deadline):
 assert n=='P0087-large'
 risk=n=='P0087-large'
 D=a['duration'];S,N=D.shape
 assert np.min(D)>0 and np.min(a['shift_start'])>=0
 assert all(np.min(a[k])>=0 for k in ['staff_open','room_open','staff_ot','room_ot']+(['wait_cost','staff_idle','room_idle'] if risk else []))
 if risk:
  order=np.argsort(-D.sum(1));volume=S*(1.-d['gamma'])
  tail=order[:math.ceil(volume)]
  w=np.minimum(1.,np.maximum(0.,volume-np.arange(len(tail))))/volume
  D=D[tail];S=len(tail)
  assert np.min(w)>=0 and abs(w.sum()-1.)<1.e-9 and np.max(w)<=1/volume+1.e-14
 else:w=np.ones(S)/S
 rel=a['shift_start'][a['staff']]
 # Shortest possible starts after one/two operations on a resource path.
 # Keep distinct first and second jobs and allow all eligible predecessors.
 staff=a['staff'];room=a['room']
 def shared(t,i,j):return any(x in t[j]for x in t[i])
 adj=[[j for j in range(N)if i!=j and (shared(staff,i,j)or shared(room,i,j))]for i in range(N)]
 first=D+rel.min(1)
 lag1=np.array([first[:,adj[i]].min(1)for i in range(N)])
 lag2=np.array([np.minimum.reduce([D[:,j]+first[:,[k for k in adj[j]if k!=i]].min(1) for j in adj[i] if len(adj[j])>1])for i in range(N)])
 assert lag2.shape==(N,S)
 horizon=d['room_end']
 factors=[]
 for family in ('staff','room'):
  T=a[family];assert T.shape==(N,2)
  for k in range(len(a[family+'_open'])):
   ids=np.flatnonzero((T==k).any(1)).tolist()
   h=len(ids);assert h<=6
   # Code = 4 * min(depth,2) + 2 * staff option + room option.
   # A longest path rank 0 or 1 may occur once on either resource.
   # Different jobs with rank 2+ can share a resource in either order.
   B=4**h
   keys=np.zeros((12,)*h,dtype='i4')
   early=np.zeros_like(keys);nextone=np.zeros_like(keys)
   for j,i in enumerate(ids):
    x=np.arange(12,dtype='i4').reshape((1,)*j+(12,)+(1,)*(h-j-1))
    chosen=T[i,((x//2)%2 if family=='staff'else x%2)]==k
    primary=chosen*(x<4)
    keys+=chosen*(x//4+1)*(4**j)+B*primary*((x//2)%2)
    early+=primary;nextone+=chosen*((x>=4)&(x<8))
   keys[(early>1)|(nextone>1)]=2*B
   table=np.full(2*B+1,np.inf)
   for key in np.unique(keys):
    if key==2*B:continue
    u,bits=divmod(int(key),B)
    labels=[(bits//4**j)%4 for j in range(h)]
    members=[i for i,v in zip(ids,labels) if v]
    rest=[i for i,v in zip(ids,labels)if v==3]
    work=D[:,members].sum(axis=1)
    end=np.zeros(S);loss=np.zeros(S);fixed=0.
    if 1 in labels:
     i=ids[labels.index(1)]
     end=D[:,i]+rel[i,u]
    if 2 in labels:
     i=ids[labels.index(2)]
     # If there is no predecessor on the current resource, the job's
     # depth-one predecessor must use the other resource and cannot
     # belong to this same resource group. This uses the canonical DAG
     # retaining ONLY shared-resource arcs; disjoint extra arcs are removed.
     if 1 not in labels:
      other=room if family=='staff'else staff
      allowed=[j for j in adj[i]if j not in members and shared(other,i,j)]
      if not allowed:continue
      start=first[:,allowed].min(1)
     else:start=np.maximum(end,lag1[i])
     end=start+D[:,i]
     if family=='room' and risk:loss+=a['wait_cost'][i]*np.maximum(0.,start-horizon)
    if rest:
     # Every remaining start has at least two preceding operations.
     # Prefix sums of shortest remaining durations bound all kth starts.
     t0=np.maximum(end,lag2[rest].min(axis=0))
     end=t0+D[:,rest].sum(axis=1)
     if family=='room' and risk:
      prior=np.zeros((S,len(rest)))
      if len(rest)>1:prior[:,1:]=np.cumsum(np.sort(D[:,rest],axis=1)[:,:-1],axis=1)
      waits=np.maximum(0.,prior+t0[:,None]-horizon)
      weights=np.sort(a['wait_cost'][rest])[::-1]
      loss+=np.sum(waits*weights,axis=1)
    if family=='staff':
     if a['on_call'][k]:
      if members:fixed=float(a['staff_open'][k])
     else:
      opening=a['shift_start'][k]
      overtime=np.maximum(0.,end-a['shift_end'][k])
      loss+=a['staff_ot'][k]*overtime
      if risk:
       idle=a['shift_end'][k]-opening-work+overtime
       loss+=a['staff_idle'][k]*np.maximum(0.,idle)
    elif members:
     fixed=float(a['room_open'][k])
     overtime=np.maximum(0.,end-horizon)
     loss+=a['room_ot'][k]*overtime
     if risk:loss+=a['room_idle'][k]*np.maximum(0.,horizon+overtime-work)
    table[key]=fixed+np.sum(w*loss)
   factors.append((ids,table[keys]))
 return factors
from numba import njit
import time,json
@njit
def exact_depth(q,a,b,order):
 # Check the truncated depth labels in a canonical shared-resource DAG.
 nr=len(q)
 for t in range(nr):
  i=order[t];depth=q[i]//4
  if depth==0:continue
  ok=False
  for j in order[:t]:
   if (a[i]==a[j] or b[i]==b[j])and q[j]//4>=depth-1:
    ok=True;break
  if not ok:return False
 return True
@njit
def recourse(a,b,order,D,w,full,release,end,call,staffot,roomot,sidle,ridle,wait,H,gamma):
 # Earliest actual starts ignore planned appointments. Any feasible start
 # is no earlier. Waiting is at least max(0,start-H), overtime and idle
 # are monotone in completion at a fixed scenario workload. All terms
 # here are convex in the duration vector for a fixed common ordering.
 S,N=D.shape
 regs=len(release);rooms=len(roomot)
 F=np.empty(regs);R=np.empty(rooms);W=np.empty(regs);V=np.empty(rooms)
 loss=np.zeros(S)
 for j in range(S):
  F[:]=release;R[:]=0;W[:]=0;V[:]=0
  for i in order:
   u=a[i];v=b[i];d=D[j,i];start=max(F[u],R[v])
   if gamma>0:
    loss[j]+=wait[i]*max(0.,start-H);W[u]+=d;V[v]+=d
   F[u]=R[v]=start+d
  for u in range(regs):
   if call[u]:continue
   ot=max(0.,F[u]-end[u]);loss[j]+=ot*staffot[u]
   if gamma>0:loss[j]+=sidle[u]*max(0.,end[u]-release[u]-W[u]+ot)
  for v in range(rooms):
   if R[v]>0:
    ot=max(0.,R[v]-H);loss[j]+=ot*roomot[v]
    if gamma>0:loss[j]+=ridle[v]*max(0.,H-V[v]+ot)
 if not full:return np.sum(w*loss)
 if gamma==0:return np.mean(loss)
 z=np.sort(loss)
 volume=S*(1.-gamma);k=int(volume)
 return (z[S-k-1]*(volume-k)+np.sum(z[S-k:]))/volume

@njit
def evaluate(q,cut,st,rm,fs,fr,coarse,w,D,release,end,call,staffot,roomot,sidle,ridle,wait,H,gamma):
 N=len(q);a=np.empty(N,np.int64);b=np.empty(N,np.int64)
 order=np.empty(N,np.int64)
 z=0;fixed=0.
 for depth in range(3):
  for i in range(N):
   if q[i]//4!=depth:continue
   a[i]=st[i,(q[i]//2)%2];b[i]=rm[i,q[i]%2]
   newa=call[a[i]];newb=True
   for t in range(z):
    if a[order[t]]==a[i]:newa=False
    if b[order[t]]==b[i]:newb=False
   if newa:fixed+=fs[a[i]]
   if newb:fixed+=fr[b[i]]
   order[z]=i;z+=1
  if depth==1:offset=z
 best=cut;bestOrder=order.copy();count=0;full=0;open_orders=[order.copy()]
 while True:
  if exact_depth(q,a,b,order):
   count+=1
   cost=fixed+recourse(a,b,order,coarse,w,False,release,end,call,staffot,roomot,sidle,ridle,wait,H,gamma)
   if cost<best:
    full+=1
    val=fixed+recourse(a,b,order,D,w,True,release,end,call,staffot,roomot,sidle,ridle,wait,H,gamma)
    if val+1.e-5<cost:raise ValueError("Jensen failure")
    if val<best:open_orders.append(order.copy())
  # Lexicographically enumerate every total order within depth 2+.
  i=N-2
  while i>=offset and order[i]>=order[i+1]:i-=1
  if i<offset:break
  j=N-1
  while order[j]<=order[i]:j-=1
  order[i],order[j]=order[j],order[i];l=i+1;r=N-1
  while l<r:
   order[l],order[r]=order[r],order[l];l+=1;r-=1
 return count,full,open_orders

@njit
def affine(staff,room,order,plan,D,end,call,so,ro,si,ri,wait,H,gamma):
 # A chosen critical path at each max gives a valid subgradient. Every start
 # is a max of affine functions of planned starts. Overtime, idle and
 # actual-minus-planned waiting all remain convex under this substitution.
 S,N=D.shape
 ns=len(call);nr=len(ro)
 F=np.empty(ns);R=np.empty(nr);W=np.empty(ns);V=np.empty(nr)
 last_s=np.empty(ns,dtype=np.int64);last_r=np.empty(nr,dtype=np.int64)
 source=np.empty(N,dtype=np.int64)
 loss=np.zeros(S);slope=np.zeros((S,N))
 for j in range(S):
  F[:]=0.;R[:]=0.;W[:]=0.;V[:]=0.
  for i in order:
   u=staff[i];v=room[i];start=plan[i];pred=i
   if F[u]>start:start=F[u];pred=last_s[u]
   if R[v]>start:start=R[v];pred=last_r[v]
   source[i]=pred
   duration=D[j,i];F[u]=R[v]=start+duration;W[u]+=duration;V[v]+=duration
   last_s[u]=last_r[v]=pred
   loss[j]+=wait[i]*(start-plan[i]);slope[j,pred]+=wait[i];slope[j,i]-=wait[i]
  for k in range(ns):
   if call[k]:continue
   ot=max(0.,F[k]-end[k]);idle=max(0.,end[k]-so[1,k]-W[k]+ot)
   loss[j]+=ot*so[0,k]+idle*si[k]
   if ot>0:slope[j,last_s[k]]+=so[0,k]+(si[k]if idle>0 else 0.)
  for k in range(nr):
   if R[k]>0:
    ot=max(0.,R[k]-H);idle=max(0.,H-V[k]+ot)
    loss[j]+=ot*ro[k]+idle*ri[k]
    if ot>0:slope[j,last_r[k]]+=ro[k]+(ri[k]if idle>0 else 0.)
 volume=S*(1.-gamma)
 order_tail=np.argsort(loss)[::-1]
 grad=np.zeros(N);val=0.
 for k in range(int(math.ceil(volume))):
  i=order_tail[k]
  w=min(1.,volume-k)/volume
  val+=loss[i]*w;grad+=slope[i]*w
 return val,grad

def appointment_bound(d,a,q,o,threshold,deadline):
 from scipy.optimize import linprog
 N=len(o);D=a['duration'];H=d['room_end'];idx=np.arange(N)
 s=a['staff'][idx,(q//2)%2];r=a['room'][idx,q%2]
 low=a['shift_start'][s];high=np.full(N,H);call=a['on_call']
 # Jobs without predecessors never benefit from being booked later.
 # Bringing them to their own earliest release leaves their own waiting at
 # zero and weakly decreases all subsequent waiting and overtime. Even so,
 # lower supports are minimized over the whole box for conservatism.
 booked=np.where(q<4,low,high)
 fee=a['staff_open'][np.unique(s[call[s]])].sum()+a['room_open'][np.unique(r)].sum()
 args=[D,a['shift_end'],call,np.stack([a['staff_ot'],a['shift_start']]),a['room_ot'],a['staff_idle'],a['room_idle'],a['wait_cost'],H,d['gamma']]
 lower=-math.inf;upper=math.inf;cuts=[];rhs=[]
 for it in range(250):
  if time.time()>deadline-14:raise TimeoutError
  val,g=affine(s,r,o,booked,*args);val+=fee
  if val<upper:upper=val;best=booked.copy()
  cuts.append(g);rhs.append(val-g@booked)
  A=np.asarray(cuts);b=np.asarray(rhs)
  # Minimize the convex piecewise-linear envelope over the appointment box.
  lp=linprog(np.r_[np.zeros(N),1.],A_ub=np.c_[A,-np.ones(len(b))],b_ub=-b,
             bounds=list(zip(low,high))+[(None,None)],method='highs-ds',
             options={'threads':1,'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8})
  if lp.success:
   weights=np.maximum(0.,-lp.ineqlin.marginals);assert weights.sum()>0
   weights/=weights.sum()
   booked=np.clip(lp.x[:-1],low,high)
  else:
   weights=np.zeros(len(b));weights[-1]=1.
  # Never trust the LP primal as a certificate. Any nonnegative mixture
  # of the supports remains below the true objective on the full box.
  coeff=weights@A
  bound=weights@b+np.minimum(low*coeff,high*coeff).sum()
  lower=max(lower,bound)
  assert lower<=upper+1.e-6
  if lower>threshold+1.e-6 or upper-lower<1.e-7 or not lp.success:break
 return lower,upper,best,it+1

def solve(n,d,a,out,deadline):
 risk=n=='P0087-large';D=np.ascontiguousarray(a['duration'])
 S,N=D.shape
 assert risk and (S,N)==(28001,20)
 assert np.all(a['shift_start']<=a['shift_end'])and np.all(D>0)
 fac=factors_for(n,d,a,out,deadline)
 base,chain=decompose(fac)
 print('decomposed',base,flush=True)
 # Choose one common probability vector for a Jensen lower envelope.
 # If that cannot certify the cutoff, recompute all 28,001 scenarios.
 p=np.argsort(-D.sum(1))
 mass=S*(1.-d['gamma'])if risk else S
 p=p[:math.ceil(mass)]
 nw=np.minimum(1.,np.maximum(0.,mass-np.arange(len(p))))/mass
 iv=np.array_split(np.arange(len(p)),16 if risk else 20)
 w=np.array([nw[k].sum()for k in iv])
 coarse=np.array([(nw[k,None]*D[p[k]]).sum(axis=0)/w[j] for j,k in enumerate(iv)])
 assert np.all(w>0) and abs(w.sum()-1)<1.e-10
 args=[a['staff'],a['room'],a['staff_open'],a['room_open'],coarse,w,D,a['shift_start'],a['shift_end'],a['on_call'],a['staff_ot'],a['room_ot']]
 args+=[a.get(k,np.zeros(N))for k in ('staff_idle','room_idle','wait_cost')]
 args+=[d['room_end'],d.get('gamma',0.)]
 cutoff=9703.94 if risk else 3670.31
 best=cutoff;chosen=None;counter=checked=full=0
 best_sol=None;upper=math.inf;seen=set();lp_count=0
 import surgery87,theatre32
 for q,lb in branches(chain,N,cutoff+1.e-4,base):
  counter+=1
  if time.time()>deadline-10:
   print('incomplete',counter,flush=True)
   return dict(bound=base-1.e-5,method='Depth factors only; incomplete enumeration discarded')
  if lb>=best+1.e-5:continue
  z,m,orders=evaluate(q,best+1.e-5,*args)
  checked+=z;full+=m
  for order in orders[1:]:
   idq=np.arange(N)
   staff=a['staff'][idq,(q//2)%2];room=a['room'][idq,q%2]
   pos=np.argsort(order)
   relation=((staff[:,None]==staff)|(room[:,None]==room))&(pos[:,None]<pos)
   key=((q%4).tobytes(),relation.tobytes())
   if key in seen:continue
   seen.add(key)
   try:l,u,p,ncuts=appointment_bound(d,a,q,order,best,deadline)
   except TimeoutError:
    return dict(bound=base-1.e-5,method='Depth factors only; discarded incomplete appointment enumeration')
   lp_count+=ncuts
   if u<upper:
    sol=theatre32.make(d,a,q%4,order,p)
    report=surgery87.verify(d,a,sol)
    assert report['passed'] and abs(report['objective']-u)<1.e-6
    upper=report['objective'];best_sol=sol
    print('new feasible',counter,upper,ncuts,flush=True)
   if l<best:
    chosen=dict(codes=q.tolist(),order=order.tolist());best=l
    print('new lower witness',counter,best,chosen,flush=True)
 assert base<=best+1.e-5
 info=dict(leaves=counter,orders=checked,full=full,cutoff=cutoff,best=best,choice=chosen,base=base,appointments=len(seen),supports=lp_count,upper=upper)
 print('complete',info,flush=True)
 (Path(out)/'depth36.json').write_text(json.dumps(info))
 outcome=dict(bound=best-.0001,method='Complete elimination below incumbent cutoff, topological reconstruction and Jensen screening with full recourse')
 outcome['method']='Complete restricted depth enumeration; global common-appointment CVaR supporting hyperplanes'
 if best_sol is not None:
  outcome.update(solution=best_sol,full_order_enumeration=True,uncushioned_lower_bound=best)
  print('unadjusted interval',best,upper,flush=True)
 return outcome

