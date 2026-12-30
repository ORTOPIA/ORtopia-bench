from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0488-calvert-major-oak-2024'
ANSWER=PROJECT/'solutions'/'real'/'P0488-calvert-major-oak-2024'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0488'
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

def order488(x,policy):
 # One fresh common (capacity,demand) atom is drawn each period. The decision can
 # see the delivery but never its capacity or demand. Keep histories disjoint.
 atoms=x['paired_triples'];total=sum(t[2] for t in atoms)
 assert total==108 and x['horizon']==4 and x['lead_time']==1
 h=F(x['holding_cost']);b=F(x['lost_sales_penalty']);calls=Counter();hits=Counter()
 def stage(t,stock,pipe,states,receipts):
  seen={};loss=F(0)
  for cap,demand,n in atoms:
   delivery=min(pipe,cap);on=stock+delivery
   if delivery not in seen:
    # No upper bound is needed. Above the largest supply atom an order
    # still determines the observed pipeline and saturates future deliveries.
    q=inside(policy(t,states+((stock,pipe),),receipts+(delivery,)),0)
    seen[delivery]=q;calls[t]+=1
   q=seen[delivery];carry=max(0,on-demand)
   pay=h*carry+b*max(0,demand-on)
   if t<4 and t>1:pay+=stage(t+1,carry,q,states+((stock,pipe),),receipts+(delivery,))
   loss+=n*pay
  # At t=1 all atoms lead to the same next observed inventory; no first
  # demand is visible because initial on-hand and pipeline are exactly zero.
  if t==1:
   assert stock==pipe==0 and set(seen)=={0}
   loss+=total*stage(2,0,seen[0],((0,0),),(0,))
  return loss/total
 return stage(1,0,0,(),()),dict(calls)
