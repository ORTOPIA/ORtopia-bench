from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0440-real-contract-network-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0440-real-contract-network-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0440'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
from fractions import Fraction as F

from collections import Counter

import math

def response(r,K0,ab,at,w_c,w_t):
    c0=F(r['c']);wc0=F(w_c);wt0=F(w_t);mu=F(r['volume']);K0=F(K0)
    assert 0<c0<=wc0<=wt0<=1 and K0>0 and mu>0 and 0<=ab<=1 and 0<=at<=1
    k=r['shape'];assert type(k)==int and k>=1
    wc,wt,c=map(float,(wc0,wt0,c0))
    rate=float(k/mu);K=float(K0*k/mu);gap=float(1-wc0);discount=float(1-wc0/wt0)
    fact=math.factorial(k)
    # Thresholds and quantities in the root search use rate-one Erlang units.
    def tail(v):
        term=math.exp(-v);total=term
        for j in range(1,k):
            term*=v/j;total+=term
        return total
    def cdf(v):
        if v>=k:return 1-tail(v)
        term=total=math.exp(-v)*v**k/fact
        j=k
        while term>total*1e-16:
            j+=1;term*=v/j;total+=term
        return total
    def xf(v):return math.exp(-v)*v**k/(fact//k)
    def phi(v):return tail(v)-ab*xf(v)
    def integral(v):return k*cdf(v)-xf(v)+v*tail(v)
    def loan(v):return (1-ab)*integral(v)+ab*v*tail(v)
    def root(fn,l,h):
        assert fn(l)>=-1e-12 and fn(h)<=1e-12
        for _ in range(55):
            v=(l+h)/2
            if fn(v)>0:l=v
            else:h=v
        return (l+h)/2
    if wc0==1:
        q=qc=b=t=0.;mode='cash'
    elif cdf(K/wc)>=gap:
        q=qc=root(lambda u:gap-cdf(u),0,K/wc);b=t=0.;mode='cash'
        assert abs(tail(q)-wc)<1.e-9 and wc*q<=K+1.e-9
    else:
        high=2.*k
        while discount-cdf(high)-ab*xf(high)>0:high*=2
        b0=root(lambda u:discount-cdf(u)-ab*xf(u),0,high) if discount else 0.
        def surplus(u):
            q0=(K+loan(u))/wc
            return (gap-cdf(q0))*tail(u)-ab*xf(u)*tail(q0)
        # Compare the bank-only solution against the marginal trade threshold,
        # using (2), (5) and (69), not an unnamed threshold alias.
        if surplus(b0)<=0 and b0>0:
            b=t=root(surplus,0,b0);q=qc=(K+loan(b))/wc;mode='bank'
            assert abs(tail(q)*(1-ab*xf(b)/tail(b))-wc)<1.e-9 and phi(b)+1.e-9>=wc/wt
        else:
            b=b0;qc=(K+loan(b))/wc
            def margin(y):
                t0=b+wt*(y-qc)
                return float(1-wt0)+wt*cdf(t0)-cdf(y) if y<k else tail(y)-wt*tail(t0)
            hi=max(2*qc,2.*k)
            while margin(hi)>0:hi*=2
            q=root(margin,qc,hi);t=b+wt*(q-qc);mode='mixed'
            assert abs(phi(b)-wc/wt)<1.e-9 and abs(tail(q)-wt*tail(t))<1.e-9
            C=(K+loan(b))/phi(b)-b
            assert abs((t+C)*tail(t)-q*tail(q))<1.e-8
        assert abs(wc*qc-K-loan(b))<1.e-8 and abs(t-b-wt*(q-qc))<1.e-8
        principal=loan(b)
        if principal>0:
            rb=b/principal-1
            assert rb>=-1.e-8 and abs((1+rb)*principal-b)<1.e-8
    assert 0<=qc<=q+1.e-8 and 0<=b<=t+1.e-8 and t<=q+1.e-8
    value=(-c*q+wc*qc+(1-at)*(integral(t)-integral(b)-(t-b)*tail(t))+(t-b)*tail(t))/rate
    if mode!='cash':
        alt=(K+integral(t)-c*q-ab*(integral(b)-b*tail(b))-at*(integral(t)-integral(b)-(t-b)*tail(t)))/rate
        assert math.isclose(alt,value,rel_tol=1.e-9,abs_tol=1.e-8)
    return [mode,q/rate,qc/rate,b/rate,t/rate,value]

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
    if n == 440:
        assert len(z) == 2
        return m.response(b, b['K'], float(F(b['alpha_b'])), float(F(b['alpha_t'])), *z)
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=[None]*len(d)
    values=[scalar(440,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']

    print(json.dumps(replay(x,d),default=str,allow_nan=False))
