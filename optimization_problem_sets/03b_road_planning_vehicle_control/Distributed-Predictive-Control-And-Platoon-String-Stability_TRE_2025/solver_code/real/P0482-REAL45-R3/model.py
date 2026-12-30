from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0482-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0482-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0482'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from pathlib import Path

from fractions import Fraction as F

from itertools import product

from collections import defaultdict

from copy import deepcopy

import hashlib,math,json,os,sys

sys.dont_write_bytecode=True

ROOT=Path(__file__).resolve().parent



def rd(p):return json.loads(Path(p).read_bytes())

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def digest(obj):return hashlib.sha256(json.dumps(obj,ensure_ascii=False,separators=(',',':'),sort_keys=True,default=str,allow_nan=False).encode()).hexdigest()

def q(v):
 if type(v)not in (int,str,float,F):raise TypeError('invalid scalar')
 return F(str(v))if type(v)!=F else v

def require(ok,reason):
 if not ok:raise ValueError(reason)

def reject(fn,part):
 try:fn()
 except (ValueError,AssertionError,TypeError,KeyError,ArithmeticError,IndexError)as err:
  if part not in str(err):raise
  return str(err)
 raise AssertionError('invalid candidate accepted: '+part)



import csv,zipfile,io

from functools import lru_cache

N,H,B=6,60,7

S=10**10

def radnorm(z):
 # Exact directed enclosures of sqrt(z). Previous checker adds one unit even on an exact square.
 a=10**12;i=math.isqrt(z.numerator*a*a//z.denominator)
 return F(i,a),F(i+1,a)

def dprod(a,b):
 assert len(a)==len(b)
 return sum(j*k for j,k in zip(a,b))

def allsame(x):return all(v==x[0]for v in x)

class Group:
 def __init__(self,d,x):
  self.d=d;self.x=x
  t=x['parameters'];D=q(x['dt']);l=q(t['standstill_gap_m']);ht=q(t['time_headway_s']);J=D*q(t['integral_gain']);beta=q(x['beta'])
  require((x['H'],x['followers'],x['fork_step'],x['local_vehicle'],x['reference_vehicle'])==(60,6,15,1,0),'registered dimensions')
  assert (D,l,ht,J,beta)==(F(1,5),5,F(87,100),F(1,10),F(4,5))
  assert x['model']==x['model_sha256']==d['model_sha']
  assert t['Q']==9 and t['R']==1 and t['F']==[[1,0],[0,1]]
  self.D=D;self.l=l;self.ht=ht;self.J=J;self.beta=beta
  self.tube(t)
  source=[F(u,1000)for u in x['past_leader_speeds_mm_s']][::-1]
  assert len(source)==H+1
  self.X=[]
  for i in range(1,N+1):
   n=int(i*ht/D);r=i*ht-n*D
   v=source[n]+r*(source[n+1]-source[n])/D
   dist=sum(D*(source[k]+source[k+1])/2 for k in range(n))+r*(source[n]+v)/2
   self.X.append((-i*l-dist,v))
  require(self.X==[tuple(map(q,v))for v in x['exact_initial']],'shifted initial states')
  assert [[float(z)for z in v]for v in self.X]==x['initial_pos_m_speed_m_s']
  self.speeds=[list(map(q,v))for v in x['leader_branch_speeds_m_s']]
  assert len(self.speeds)==B and all(len(row)==H+1 and row[0]==source[0]for row in self.speeds)
  assert [q(j)/1000 for j in x['announced_reference_speeds_mm_s']]==self.speeds[3]
  self.lead=[];self.messages={};self.inputs={}
  for b,speed in enumerate(self.speeds):
   p=[F()]
   for v in speed[:-1]:p.append(p[-1]+D*v)
   self.lead.append(p)
   prev=list(zip(p,speed));spf=[F()]*(H+1)
   for i,(p0,v0)in enumerate(self.X,1):
    # The zero-input assumption and nearest predecessor are public BEFORE optimization.
    own=[(p0+k*D*v0,v0)for k in range(H+1)]
    sa=[];acc=F()
    for (pos,vel),(pp,_)in zip(own,prev):
     e=pos-pp+l+ht*vel;acc+=J*e;sa.append(e+acc)
    c=[beta*s0-si for s0,si in zip(spf,sa)]
    self.messages[b,i]=(own,prev,spf,sa,c)
    self.inputs[b,i]=dict(time=0,vehicle=i,predecessor=i-1,history=[],initial=[p0,v0],H=H,dt=D,parameters=t,beta=beta,assumed_state=own,assumed_input=[0]*H,predecessor_assumed_state=prev,predecessor_sliding=spf)
    prev=own;spf=sa
  assert allsame([v[:16]for v in self.speeds])and allsame([p[:17]for p in self.lead])
  assert len({tuple(v)for v in self.speeds})==B
  # Independently compute the impulse response by solving the Euler equations, one basis control at a time.
  self.columns=[]
  for j in range(H):
   p=v=s=F();column=[]
   for k in range(H+1):
    err=p+ht*v;s+=J*err
    column.append((p,v,err+s))
    p,v=p+D*v,v+D*(j==k)
   self.columns.append(column)
  W=x['disturbance_replay_m_s2']
  assert len(W)==B and all(len(z)==N for z in W)
  for row in W:
   for a in row:require(len(a)==H and all(self.wlo<=q(v)<=self.whi for v in a),'disturbance tape')
  assert allsame([[a[:15]for a in row]for row in W])
 def tube(self,t):
  self.W=[(q(v)*q(r),q(w)*q(r)) for (v,w),r in zip(t['tube_generators'],t['tube_halfwidths'])]
  assert self.W==[(F(1,20),F(-1,20)),(F(1,20),F(-2,20))]
  self.K=tuple(map(q,t['feedback']))
  self.wlo,self.whi=map(q,t['disturbance_interval'])
  assert (self.wlo,self.whi)==(F(-3,100),F(3,100)) and t['disturbance_gain']==1
  corners=[tuple(a*r+b*s for r,s in zip(*self.W))for a,b in product((-1,1),repeat=2)]
  self.Xreal=[tuple(map(q,t[k]))for k in ('position_limits_m','speed_limits_m_s')]
  self.Ureal=tuple(map(q,t['acceleration_limits_m_s2']))
  self.Xnom=[(lo-min(g),hi-max(g))for (lo,hi),g in zip(self.Xreal,zip(*corners))]
  adj=[dprod(self.K,z)+q(t['disturbance_gain'])*w for z,w in product(corners,[self.wlo,self.whi])]
  self.lo,self.hi=self.Ureal[0]-min(adj),self.Ureal[1]-max(adj)
  assert self.Xnom==[(F(-4689,10),F(4689,10)),(F(15,100),F(3885,100))] and (self.lo,self.hi)==(F(-352,100),F(332,100))
  for (p,v),w in product(corners,[self.wlo,self.whi]):
   self.error(p+self.D*v,v+self.D*(dprod(self.K,(p,v))+w))
 def error(self,p,v):
  require(max(abs(2*p+v),abs(-p-v))<=F(1,20),'tube violation')
 def lower(self,b,i,dual):
  a,r,g,h=dual
  require(list(map(len,dual))==[H+1,H,H,H] and all(type(z)==int for row in dual for z in row),'dual dimension')
  require(max(map(abs,a[:-1]))<=3*S and max(map(abs,r))<=S and max(u*u+v*v for u,v in zip(g,h))<=S*S,'dual support')
  c=self.messages[b,i][4]
  value=dprod(a,c)
  for j,column in enumerate(self.columns):
   slope=r[j]-a[H]*column[H][2]
   for k in range(j+1,H):
    dp,dv,ds=column[k];slope+=g[k]*dp+h[k]*dv-a[k]*ds
   value+=min(slope*self.lo,slope*self.hi)
  return value/S
 def primal(self,b,i,u):
  own,prev,spf,sa,c=self.messages[b,i]
  p,v=self.X[i-1];acc=lo=hi=F();path=[]
  for k in range(H+1):
   path.append((p,v))
   require(all(l<=w<=h for w,(l,h)in zip((p,v),self.Xnom)),'tight state')
   e=p-prev[k][0]+self.l+self.ht*v;acc+=self.J*e
   surface=self.beta*spf[k]-e-acc
   if k==H:
    require(surface==0,'terminal surface');break
   require(self.lo<=u[k]<=self.hi,'tight action')
   p0,v0=own[k]
   l,r=radnorm((p-p0)**2+(v-v0)**2)
   cost=3*abs(surface)+abs(u[k]);lo+=cost+l;hi+=cost+r
   p,v=p+self.D*v,v+self.D*u[k]
  return lo,hi,path
 def replay(self,b,paths,controls):
  real=self.X.copy();small=small_real=F(10000);w=self.x['disturbance_replay_m_s2'][b]
  actual_log=[]
  for k in range(H+1):
   front=afront=self.lead[b][k];row=[]
   for j,((p,v),traj)in enumerate(zip(real,paths)):
    a,h=traj[k];small=min(small,front-a);small_real=min(small_real,afront-p)
    front,afront=a,p
    self.error(p-a,v-h)
    require(all(l<=u<=r for u,(l,r) in zip((p,v),self.Xreal)),'actual state')
    if k==H:continue
    # (12) does not add the separate k_d disturbance term used in the input tightening.
    act=controls[j][k]+dprod(self.K,(p-a,v-h))
    require(self.Ureal[0]<=act<=self.Ureal[1],'actual control')
    row.append((p,v,act))
    real[j]=(p+self.D*v,v+self.D*(act+q(w[j][k])))
   actual_log.append(row)
  return small,small_real,actual_log
 def pack(self,s):
  fields=dict(shared_sha256=self.d['input_sha'],model_sha256=self.d['model_sha'],decision_sha256=self.d['decision_sha'])
  index=[]
  for b,i in product(range(B),range(1,N+1)):
   v=s['branches'][b]
   index.append(dict(branch=b,follower=i,model_sha=self.d['model_sha'],local_input_sha=digest(self.inputs[b,i]),message_sha=digest(self.messages[b,i][:3]),decision_sha=digest(v['controls'][i-1]),proof_sha=digest(v['duals'][i-1])))
  return dict(**fields,index=index,solution=s)
 def check(self,bundle):
  require(set(bundle)=={'shared_sha256','model_sha256','decision_sha256','index','solution'},'unexpected joint objective or field')
  require(bundle['shared_sha256']==self.d['input_sha']and bundle['model_sha256']==self.d['model_sha'],'model or input binding')
  s=bundle['solution']
  require(set(s)=={'input','branches','dual_scale'}and s['input']==self.d['input_sha'] and s['dual_scale']==S and len(s['branches'])==7,'branch count or identity')
  for branch in s['branches']:
   require(set(branch)=={'controls','duals','nominal_min_gap','replayed_min_gap'} and len(branch['controls'])==N==len(branch['duals']),'missing member')
  index=bundle['index']
  require([(p['branch'],p['follower'])for p in index]==list(product(range(B),range(1,N+1))),'complete ordered index')
  expected=self.pack(s)
  require(index==expected['index'],'member digest mismatch')
  us=[[[q(a)for a in u] for u in v['controls']]for v in s['branches']]
  agreement=self.x['fork_step']
  for j in range(N):
   require(all(len(v[j])==H for v in us),'decision horizon')
   require(allsame([v[j][:agreement]for v in us]),'common commitment')
  groups=defaultdict(list);members=[];physical=[];hist=[]
  for b,branch in enumerate(s['branches']):
   paths=[]
   for idx,u in enumerate(us[b]):
    i=idx+1
    record=index[b*N+idx]
    groups[record['local_input_sha']].append(record['decision_sha'])
    plo,phi,path=self.primal(b,i,u);paths.append(path)
    lower=self.lower(b,i,branch['duals'][idx])
    require(0<lower<=phi and (phi-lower)*100<lower,'certificate gap')
    members.append(dict(**record,objective_interval=[plo,phi],lower_exact=lower,upper_exact=phi,relative_gap=float((phi-lower)/lower),nominal_trajectory_digest=digest(path),terminal_surface=0))
   m,w,tracking=self.replay(b,paths,us[b]);hist.append(tracking[:agreement])
   require(float(m)==branch['nominal_min_gap']and float(w)==branch['replayed_min_gap'],'physical diagnostic mismatch')
   physical.append(dict(branch=b,nominal_min_gap=m,replayed_min_gap=w,policy_replay_digest=digest(tracking)))
  require(allsame(hist),'replay history')
  # Equal local announcements generate equal commands in this specific recorded witness.
  require(all(allsame(v)for v in groups.values()),'identical local data consistency')
  def sameprefix(a):return next((k for k in range(len(a[0]))if not allsame([v[k]for v in a])),len(a[0]))
  shared_action=[sameprefix([z[i]for z in us])for i in range(N)]
  common=dict(leader_speed_samples=sameprefix(self.speeds),leader_positions=sameprefix(self.lead),shared_control_counts=shared_action,registered_commitment=agreement,unique_local_messages=len(groups),input_identical_means_action_identical=True,leader_announced_at_t0=True,causal_with_only_streamed_speeds=False,explanation='Leader speeds at indices 0 through 15 coincide but vehicle 1 differs at k=15. With unannounced future speeds this tape is not an implementable observation-only controller. In (14) the entire assumed neighbor trajectory is sent before solving.')
  return dict(members=members,branches=physical,information=common,largest_member_gap=max(m['relative_gap']for m in members),minimum_nominal_gap=float(min(b['nominal_min_gap']for b in physical)),minimum_replay_gap=float(min(b['replayed_min_gap']for b in physical)))


def replay(x,d):return Group(dict(model_sha=x['model_sha256'],input_sha=sha(INPUT),decision_sha=d['decision_sha256']),x).check(d)
