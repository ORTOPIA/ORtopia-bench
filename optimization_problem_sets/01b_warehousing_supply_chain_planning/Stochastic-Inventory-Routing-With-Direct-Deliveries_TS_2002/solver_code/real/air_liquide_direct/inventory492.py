import math,time
from fractions import Fraction as F
import numpy as np


def inventory492(c,deadline):
 def check_time():
  if time.monotonic()>deadline:raise TimeoutError
 # Optimize a time-dependent Lagrange multiplier for the shared vehicle
 # and improve feasible reservation calendars. Only exact, full-lattice
 # backward recursions below are used for the reported endpoints.
 from scipy.optimize import minimize
 from scipy.ndimage import maximum_filter1d
 from functools import lru_cache
 sites=c['customers'];n=len(sites);truck=c['truck_kg'];H=116
 C=np.array([s['capacity_kg']for s in sites]);start=np.array([s['initial_kg']for s in sites])
 A=np.array([s['daily_kg']for s in sites]);trip=np.array([s['trip_cost']for s in sites])
 minutes=np.array([s['trip_minutes']for s in sites])
 assert c['truck_count']==1 and minutes.max()<=c['minutes']<2*minutes.min()
 assert c['discount']==.9 and c['holding_cost_per_kg']==.002 and c['shortage_cost_per_kg']==1 and c['delivery_revenue']==0
 assert np.all((start>=0)&(start<=C))and A.shape==(55,35)and A.min()>=0 and max(C.max(),A.max(),trip.max(),truck)<50000
 avg=A.mean(axis=1)
 def reserve(length):
  level=start*1.;days=[]
  for _ in range(H):
   score=np.minimum(np.minimum(C-level,truck),np.maximum(length*avg-level,0))-.3*trip
   if score.max()<=0:score=-np.divide(1+level,avg,out=np.full(n,np.inf),where=avg>0)
   j=int(score.argmax());days.append(j)
   level[j]=min(C[j],level[j]+truck);level=np.maximum(level-avg,0)
  return days
 def bysite(plan):
  return [tuple(t for t,k in enumerate(plan)if k==j)for j in range(n)]
 # Coarsen the computational search only. Compute exact gradients of
 # this auxiliary problem with fixed tie breaking by forward propagation.
 def gridmodels(step):
  models=[]
  for j in range(n):
   g=np.arange(C[j]//step+1,dtype=np.int32);q=np.rint(A[j]/step).astype(int);u,k=np.unique(q,return_counts=True)
   states=np.maximum(0,g[None,:]-u[:,None]);prob=k/35;reward=-.002*step*g-step*(prob@np.maximum(0,u[:,None]-g[None,:]))
   models.append((g,states,prob,reward,min(int(round(start[j]/step)),len(g)-1)))
  return models
 H0=64;disc=.9**np.arange(H0);factor=np.sqrt(disc);coarse=gridmodels(25)
 records=[]
 def relaxed(weight):
  check_time();tax=weight/factor
  val=disc@tax;occupancy=np.zeros(H0)
  for j,(grid,post,prob,reward,x)in enumerate(coarse):
   W=np.zeros(len(grid));choices=[]
   for t in range(H0-1,-1,-1):
    net=reward+.9*(prob@W[post])
    best=np.maximum.accumulate(net[::-1])[::-1]
    idx=np.minimum.accumulate(np.where(net>=best,grid,len(grid))[::-1])[::-1]
    improved=best-trip[j]-tax[t]
    choices.append(np.where(improved>net,idx,grid))
    W=np.maximum(net,improved)
   val+=W[x]
   p=np.zeros(len(grid));p[x]=1
   for t,a0 in enumerate(reversed(choices)):
    occupancy[t]+=p[a0!=grid].sum()
    p1=np.bincount(a0,weights=p,minlength=len(grid));p=np.bincount(post.ravel(),weights=(prob[:,None]*p1).ravel(),minlength=len(grid))
  records.append((val,tax.copy(),occupancy.copy()))
  return val,factor*(1-occupancy)
 minimize(relaxed,1800*factor,jac=True,method='L-BFGS-B',bounds=[(0,25000*f)for f in factor],options={'maxiter':90,'maxfun':125,'ftol':1e-9})
 dual=min(records,key=lambda x:x[0])[1];tax=np.rint(np.r_[dual,np.full(H-H0,dual[32:53].mean())]).astype(np.int64).tolist()
 assert len(tax)==H and 0<=min(tax)<=max(tax)<=25000
 # Site-dependent optimal quantities at each reserved opportunity.
 # Pair swaps and single-calendar substitutions may use any customer.
 def improve(step,plans):
  models=gridmodels(step)
  @lru_cache(None)
  def value(j,book):
   g,post,p,reward,x=models[j]
   future=np.full(len(g),-10*(.002*C[j]+A[j].max()))
   for t in reversed(range(H)):
    net=reward+.9*(p@future[post])
    if t in book:
     size=min(len(g),truck//step+1)
     best=maximum_filter1d(net,size=size,origin=-(size//2),mode='nearest')
     future=np.maximum(net,best-trip[j])
    else:future=net
   return future[x]
  def score(plan):return sum(value(j,book)for j,book in enumerate(bysite(plan)))
  s=sorted([(score(plan),plan[:])for plan in plans],reverse=True)
  history=[s[0][1][:]]
  best,plan=s[0]
  for _ in range(4):
   changed=False
   for t in range(43):
    check_time();i=plan[t];old=best;swap=None;books=bysite(plan)
    for other in range(t+1,min(H,t+21)):
     j=plan[other]
     if i==j:continue
     alt_i=tuple(sorted((set(books[i])-{t})|{other}));alt_j=tuple(sorted((set(books[j])-{other})|{t}))
     test=old+value(i,alt_i)-value(i,books[i])+value(j,alt_j)-value(j,books[j])
     if test>best+1.e-6:best=test;swap=other
    if swap is not None:plan[t],plan[swap]=plan[swap],plan[t];changed=True
    old=best;i=plan[t];books=bysite(plan)
    rm=value(i,tuple(u for u in books[i]if u!=t))-value(i,books[i])
    for j in range(n):
     if i==j:continue
     test=old+rm+value(j,tuple(sorted(books[j]+(t,))))-value(j,books[j])
     if test>best+1.e-6:best=test;plan[t]=j;changed=True
   for t in range(0,47,2):
    check_time()
    for u,v in ((t+1,t+3),(t+2,t+4),(t+4,t+7),(t+5,t+8)):
     if len({plan[t],plan[u],plan[v]})<3:continue
     for a,b in ((u,v),(v,u)):
      test=plan[:]
      test[t],test[a],test[b]=plan[b],plan[t],plan[a]
      z=score(test)
      if z>best+1.e-6:best=z;plan=test;changed=True
   if not changed:break
   assert abs(score(plan)-best)<1.e-4
   history.append(plan[:])
  return history
 proposals=[reserve(L)for L in [2,4,7,12,18,25]]
 candidates=improve(16,proposals)
 polished=improve(4,candidates)
 # Independently replay on the complete kg lattice and exact empirical
 # probabilities using directed micro-cost arithmetic. The no-trip tail
 # is a uniform loss bound. The dual tail has nonpositive rewards.
 micro=10**6;low=0;high=0;calendar=bysite(polished[-1])
 assert sorted(t for book in calendar for t in book)==list(range(H))
 for j,site in enumerate(sites):
  check_time()
  x=site['initial_kg'];g=np.arange(C[j]+1,dtype=np.int64);w=min(truck,C[j])+1
  u,k=np.unique(site['daily_kg'],return_counts=True)
  adj=[(int(b),np.maximum(g-z,0))for z,b in zip(u,k)]
  pen=sum(int(b)*np.maximum(z-g,0)for z,b in zip(u,k))*micro
  l=np.full_like(g,-10*(int(u.max())*micro+2000*C[j]));h=np.zeros_like(g)
  charge=F(str(site['trip_cost']))*micro;assert charge.denominator==1 and charge>0;cost=int(charge)
  def best(v):
   return maximum_filter1d(v,size=w,origin=-(w//2),mode='nearest')
  for day in reversed(range(H)):
   assert min(int(l.min()),int(h.min()))>-10**14 and max(int(l.max()),int(h.max()))<=0
   r=9*sum(k*l[idx]for k,idx in adj)-10*pen
   s=9*sum(k*h[idx]for k,idx in adj)-10*pen
   l=r//350-2000*g;h=-((-s)//350)-2000*g
   if day in calendar[j]:l=np.maximum(l,best(l)-cost)
   h=np.maximum(h,best(h)-cost-tax[day]*micro)
  low+=int(l[x]);high+=int(h[x])
 lo=F(low,micro);hi=F(high,micro)+sum(F(9,10)**t*p for t,p in enumerate(tax))
 assert lo<=hi<=0
 return math.nextafter(float(lo),-math.inf), polished[-1]
