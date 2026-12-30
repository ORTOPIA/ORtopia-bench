from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0498-FOOD23-PRIVATE-MLE-PRICING-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0498-FOOD23-PRIVATE-MLE-PRICING-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0498'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from collections import Counter
sys.path.insert(0,str(PROJECT/'feasibility_checker'))
import private498_math as mc
def dump(p,v):p.write_text(json.dumps(v,default=str))
"""Choose exclusions and find non-excludable price witnesses, using only public contexts."""

import numpy as np
from scipy.special import expit,ndtri
from scipy.stats import qmc
from scipy.optimize import minimize
from fractions import Fraction

pub=DATA;o=P.cwd()
d=rd(pub/'instance.json')
assert d['array_sha256']==sha(pub/'data.npz')
D=mc.D
def wins(i,theta,prices,v):
 # Fitted vector theta/1024. Lambda = 2^60 I gives a bonus no larger than
 # 512 integer price-score ticks. Every score is below the unit cap.
 if sum(t*t for t in theta)>2048**2:return False
 pairs=[mc.replay_sigmoid(sum(x*y for x,y in zip(row,theta)),64*1024) for row in v]
 return prices[i]*pairs[i][0]>max(prices[j]*pairs[j][1]for j in range(7)if j!=i)+512
def witnesses(prices,v):
 pts=qmc.Sobol(4,scramble=False).random_base2(12)[2:]
 h=ndtri(pts);h=np.r_[np.eye(4),-np.eye(4),h]
 theta=np.trunc(2048*h/np.linalg.norm(h,axis=1)[:,None]).astype(np.int64)
 theta=np.r_[np.zeros((1,4),dtype=np.int64),theta]
 V=np.array(v)/64
 raw=expit(theta@V.T/1024)*np.array(prices)
 found={}
 for i in range(7):
  rivals=[j for j in range(7)if j!=i]
  gap=raw[:,i]-raw[:,rivals].max(1);j=int(np.argmax(gap));start=theta[j]
  candidate=[int(t)for t in start]
  if wins(i,candidate,prices,v):
   found[i]=candidate;continue
  # The optimization only locates a strict rational witness. Feasibility is
  # independently checked using an outward Taylor interval and integer tests.
  def slacks(u):
   r=expit(V@u[:4])*prices
   return np.r_[4-u[:4]@u[:4],r[i]-r[rivals]-u[4]]
  res=minimize(lambda t:-t[4],np.r_[start/1024,gap[j]],method='SLSQP',constraints=dict(type='ineq',fun=slacks),options={'ftol':1e-10,'maxiter':80})
  candidate=[int(t*1024)for t in res.x[:4]]
  if wins(i,candidate,prices,v):found[i]=candidate
 return found
def solve():
 cols=mc.customers(pub,d);Tn=d['periods'];S=d['exploration_periods'];P0=65
 assert all(len(v)==Tn for v in cols)
 rows=list(zip(*(v[:P0]for v in cols)))
 assert all(np.array_equal(np.resize(v[:P0],Tn),np.asarray(v))for v in cols)
 info=[];depths=np.zeros((P0,6),dtype='<i4')
 counts=Counter()
 for n,row in enumerate(rows):
  prices,v=mc.rules(row)
  assert all(sum(z*z for z in g)<=4096 for g in v)
  eligible=[i for i in range(7)if mc.allowed(i,prices,v,d['ridge'])]
  forced=witnesses(prices,v)
  assert 6 in forced and all(i in eligible for i in forced)
  for i in eligible:
   if i>=6 or i in forced:continue
   try:mc.verify_elimination(i,17,prices,v,d)
   except ValueError:continue
   depths[n,i]=17
  keep=[i for i in eligible if i==6 or depths[n,i]==0]
  missed=[i for i in keep if i not in forced]
  counts.update(dict(eligible=len(eligible),excluded=len(eligible)-len(keep),forced=len(forced),unresolved=len(missed)))
  info.append(dict(profile_index=n,eligible=eligible,forced=forced,remaining=keep,unresolved=missed))
 idx=np.arange(S,Tn)%P0
 np.savez_compressed(o/'depths.npz',**{f'depth_{k}':depths[idx,k] for k in range(6)})
 packet=dict(problem_id='P0498',instance_id=d['instance_id'],case='H001',instance_sha256=sha(pub/'instance.json'),public_array_sha=sha(pub/'data.npz'),depth_file='depths.npz',depth_sha256=sha(o/'depths.npz'),depth_count=6*(Tn-S),witness_denominator=1024,profiles=info,counts=counts)
 dump(o/'public_solution.json',packet);print('public',counts,flush=True)
if __name__=='__main__':solve()
