from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'empirical_01'
ANSWER=PROJECT/'solutions'/'real'/'empirical_01'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0510'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from fractions import Fraction as Q
require=need


import random

import numpy as np

from scipy.integrate import quad

def v(x):return float(Q(str(x)))

def data(x):return {k:v(a)for k,a in x.items() if type(a)in(int,float) or k in ('r','rho','R','c','mu','mu_low')}

def stage510(x,w,policy,truth):
 # (bad,good) values under a single reported type. The same cash wage and output
 # are used for both responses, with a separate sensitivity for each response.
 c,bb,gg,ib,ig=policy;th=[x['theta_b'],x['theta_g']];r=x['r'];G=x['g_high'];a=x['aM']
 require(0<=c<=x['cM'] and truth in (0,1),'wage')
 require(all(math.isfinite(z)for z in (bb,gg)),'output sensitivity')
 drift=[];vol=[]
 for i,(B,h) in enumerate([(bb,ib),(gg,ig)]):
  require(h in [0,1] and (2*h-1)*(a*B-G)>=-1e-13,'effort')
  require(0<=w[i]<=th[i]*math.sqrt(x['cM'])+1e-12,'continuation rectangle')
  drift.append(r*(w[i]+G*h-th[i]*math.sqrt(c)-B*h*a))
  vol.append(r*B)
 return drift,vol,(ib,ig)[truth]*a-c

def screen(x,good,bad=None):
 if bad is None:require(good[0]<=x['R']<=good[1],'exclusion')
 else:require(bad[0]>=x['R']-1e-12 and bad[0]>=good[0]-1e-12 and good[1]>=bad[1]-1e-12,'reports')

def output_path(x,w,truth,ctrl,increments):
 # Work under the actual hire law. Supply a sequence (dt,standard_normal).
 # Euler approximations are diagnostics, distinct from the analytic witnesses.
 W=np.array(w,dtype=float);hist=[];Y=t=p=0.;r=x['r']
 for dt,n in increments:
  require(dt>0,'time');choice=ctrl(t,Y,tuple(hist),tuple(W))
  b,B,reward=stage510(x,W,choice,truth)
  dY=choice[truth+3]*x['aM']*dt+x['sigma']*math.sqrt(dt)*n
  W+=np.array(b)*dt+np.array(B)*dY
  p+=math.exp(-r*t)*(-math.expm1(-r*dt))*reward
  t+=dt;Y+=dY;hist.append((t,Y))
 stage510(x,W,ctrl(t,Y,tuple(hist),tuple(W)),truth)
 return p,W.tolist()
