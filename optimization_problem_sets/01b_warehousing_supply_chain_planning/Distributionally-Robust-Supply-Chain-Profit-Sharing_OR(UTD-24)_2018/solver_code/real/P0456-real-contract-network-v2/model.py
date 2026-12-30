from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0456-real-contract-network-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0456-real-contract-network-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0456'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
from fractions import Fraction as F

import math

def data(r):
    p,d,p2,d2,pd=map(F,r['moments'])
    f=F(r['f']);s2=d2-d*d;v=p2-p*p
    assert min(p,d,p2,d2,pd,f)>=0 and s2>0 and v>=0 and v*s2>=(pd-p*d)**2
    # On this input h'(w)>0 for h=-(w-f)Q'/Q. Verify the sufficient
    # inequality from these moments instead of assuming FOC sufficiency.
    assert 9*max(p/2-f,0)**2<8*p2/4
    s=math.sqrt(s2);p,d,p2,d2,pd,f=map(float,(p,d,p2,d2,pd,f))
    U=(p+(pd*d-s*math.sqrt(p2*d2-pd*pd))/d2)/2
    assert U>f
    beta=p2/4
    def state(w):
        a=p/2-w
        t=math.sqrt(beta-a*a);q=d+s*a/t
        pi=a*d-s*t+pd/2
        assert q>0 and pi>=-1.e-7
        h=(w-f)*s*beta/(q*t**3)
        return h,pi,q
    assert state(f)[0]==0 and abs(state(U)[1])<1.e-7
    # dPiS/dw = Q (1-gamma-h). For alpha<=0, h'>0 follows directly.
    # For alpha>0, beta-alpha^2-3(w-f)alpha =
    # beta+2alpha^2-3(p/2-f)alpha>0 by the checked bound above.
    def supplier(g):
        if g==1:return f
        if state(U)[0]<=1-g:return U
        lo,hi=f,U
        for _ in range(54):
            w=(lo+hi)/2
            if state(w)[0]<1-g:lo=w
            else:hi=w
        return (lo+hi)/2
    return p/2,f,U,state,supplier

def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

def h(x):return hashlib.sha256(canon(x)).hexdigest()

def bind(model,d,expected):
 assert set(d)=={'pid','instance_hash','decisions'} and d['pid']==model['pid']
 assert d['instance_hash']==expected
 assert type(d['decisions'])is list and len(d['decisions'])==len(model['members'])
 seen=set()
 for a,b in zip(model['members'],d['decisions'],strict=True):
  assert set(b)=={'id','fields_hash','decision'} and a['id']==b['id'] and a['fields_hash']==b['fields_hash']
  assert b['id']not in seen
  seen.add(b['id'])

def scalar(n, m, b, z, law=None):
    if n == 456:
        M, f, U, state, supplier = m.data(b)
        w0 = supplier(0)
        assert M - w0 <= z <= M - f
        t, V, Q = state(M - z)
        return [w0, Q, 1 - t, t * V]
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=[None]*len(d)
    values=[scalar(456,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']

    print(json.dumps(replay(x,d),default=str,allow_nan=False))
