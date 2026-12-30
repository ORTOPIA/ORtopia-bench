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
RESULT=ANSWER/'bounds.json'
PID='P0514'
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

def allocation514(x,policy,rng):
 n=len(x['stores']);W=F(x['warehouse_stock']);w=F(x['disposal_cost']);h=F(x['holding_cost']);b=F(x['shortage_cost']);c=F(x['shipping_cost'])
 lo,mid,hi=map(F,x['support']);inventory=tuple(map(F,x['initial_on_hand']));loss=F(0);history=[]
 for t in range(1,x['periods']+1):
  shipments=tuple(inside(u,0)for u in policy(t,inventory,W,tuple(history)))
  if len(shipments)!=n or sum(shipments)>W:raise ValueError('physical shipment infeasible')
  W-=sum(shipments);sold=[];carry=[]
  for i,q in enumerate(shipments):
   p=F(x['stores'][i]['lower_bin_probability']);l,r=(lo,mid)if rng.randrange(p.denominator)<p.numerator else (mid,hi)
   D0=l+(r-l)*F(rng.getrandbits(53),2**53)
   y=inventory[i]+q;obs=min(y,D0);sold.append(obs);carry.append(y-obs)
   loss+=c*q+h*(y-obs)+b*(D0-obs)
  history.append((inventory,shipments,tuple(sold)));inventory=tuple(carry)
 return loss+w*W
