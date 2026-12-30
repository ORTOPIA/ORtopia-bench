from optimize import *
from workload485_witness import vector
from fractions import Fraction as F
from zipfile import ZipFile
def replay(rec,o):
 secret=rd(HERE/'parameter.json')
 assert sha(pub/'instance.json')==rec['instance_sha256']==secret['instance_sha256']
 assert sha(pub/'data.npz')==rec['public_array_sha']
 assert rec['depth_sha256']==sha(o/'depths.npz')
 Tn=d['periods'];S=d['exploration_periods'];N=65
 theta=secret['unknown_theta_ticks'];assert len(theta)==4 and sum(h*h for h in theta)<=4096
 cols=mc.customers(pub,d)
 with ZipFile(o/'depths.npz') as z0:dep=[vector(z0,'depth_'+str(i),Tn-S)for i in range(6)]
 assert all(np.array_equal(np.resize(v[:N],Tn),np.asarray(v))for v in cols)
 assert all(np.array_equal(np.resize(v[:N],Tn-S),np.asarray(v))for v in dep)
 rows=list(zip(*(v[:N]for v in cols)))
 assert len(rec['profiles'])==N and rec['depth_count']==6*(Tn-S)
 e0=e1=L=U=base=high=oracle=improved=cuts=0
 bad=[];states=[];won=set()
 def multiplicity(n,j):return n//N+int(j<n%N)
 for n,row in enumerate(rows):
  prices,v=mc.rules(row)
  assert prices==sorted(set(prices)) and prices[-1]==256 and prices[0]>0
  assert all(sum(k*k for k in z0)<=4096 for z0 in v)
  eligible=[i for i in range(7) if mc.allowed(i,prices,v,d['ridge'])]
  now=eligible[:];profile=rec['profiles'][n];assert profile['eligible']==eligible
  ne=multiplicity(S,n);na=multiplicity(Tn,n)-ne
  assert na>0 and ne>0
  for i,dep_i in enumerate(dep):
   action=dep_i[(n-S)%N]
   if action:
    assert i in now and action%2 and 5<=action<=255
    mc.verify_elimination(i,action,prices,v,d)
    now.remove(i);cuts+=na
  assert now==profile['remaining'] and now
  force=[]
  for s,h in profile['forced'].items():
   j=int(s);assert len(h)==4 and all(type(u)is int for u in h)
   assert j in now and wins(j,h,prices,v)
   force.append(j);won.add(j)
  assert 6 in force
  ll=[];uu=[]
  for i,feature in enumerate(v):
   lo,hi=mc.logistic(sum(t*k for t,k in zip(feature,theta)),19)
   ll.append(lo*prices[i]);uu.append(hi*prices[i])
   band=prices[i]**2-(prices[i-1] if i else 0)**2
   e0+=band*lo*ne;e1+=band*hi*ne
  raw=min(ll[j]for j in eligible);feas=min(ll[j]for j in now);ub=min(uu[j]for j in force)
  assert raw<=feas<=ub
  base+=raw*na;L+=feas*na;U+=ub*na;high+=min(uu[j]for j in now)*na
  oracle+=max(uu)*na;improved+=na*(feas>raw)
  if ub-feas>256:bad.append(dict(n=n,remaining=now,forced=force,uncertainty=(ub-feas)/D/256*na))
  states.append(dict(type=n,explore=ne,adaptive=na,eligible=eligible,retained=now,forced=force))
 den=2*256*256*D
 lo=F(e0+512*L,den);up=F(e1+512*U,den);high=F(e1+512*high,den);base=F(e0+512*base,den)
 assert 0<lo<=high<=up<=Tn

 return dict(value=None,lower=str(lo),upper=str(up))
