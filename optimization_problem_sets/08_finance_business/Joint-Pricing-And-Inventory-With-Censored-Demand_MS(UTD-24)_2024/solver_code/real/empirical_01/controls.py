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
RESULT=ANSWER/'optimal_solution.json'
PID='P0516'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import random,statistics
from collections import Counter,defaultdict
def num(x):
 if isinstance(x,F):return x
 if type(x)not in (str,int,float):raise ValueError('scalar')
 return F(str(x))

def inside(x,l,r=None):
 v=num(x)
 if v<l or (r is not None and v>r):raise ValueError('action outside original domain')
 return v

def joint516(x,policy,rng):
 f=x['fit'];A,B,w=map(lambda k:F(str(f[k])),['intercept','decrease','residual_abs_median'])
 lo,hi,h,b,I=map(lambda k:F(x[k]),['price_lower','price_upper','holding_cost','lost_sales_penalty','opening_stock'])
 hist=[];profit=0
 for t in range(1,x['periods']+1):
  p,y=policy(t,I,tuple(hist));p=inside(p,lo,hi);y=inside(y,I)
  # Median of three U[-w,w] draws has the registered parabolic density.
  shock=w*sorted(F(rng.getrandbits(53),2**52)-1 for _ in range(3))[1]
  d=A-B*p+shock;assert d>=0
  sales=min(y,d);I=y-sales;profit+=p*sales-b*(d-sales)-h*I
  hist.append((p,y,sales))
 return profit
