from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0519-MARKVEND-SEASONAL-PIL-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0519-MARKVEND-SEASONAL-PIL-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0519'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
import math

import numpy as np

from fractions import Fraction

from functools import lru_cache

from decimal import Decimal,localcontext

@lru_cache(None)
def profile(sales):
    # Demand is zero at m=0 and otherwise Erlang(m,1), with equal
    # probability for each observed weekly sales count m.
    assert len(sales)>0 and min(sales)>=0 and sum(sales)>0
    size=len(sales);n=max(sales)
    f=tuple(sum(j>k for j in sales)for k in range(n))
    conv=tuple(sum((j+t)>k for j in sales for t in sales)for k in range(2*n))
    mu=Fraction(sum(sales),size)
    # E[min(D,D')] = integral_0^inf P(D>x)^2 dx. The scale x=z.
    q=sum(a*b*math.comb(i+j,i)*2**(2*n-i-j)for i,a in enumerate(f)for j,b in enumerate(f))
    common=Fraction(q,2*size*size*2**(2*n))
    return mu,f,conv,mu-common

def expected_excess(z,coef,mass):
    # E[(D-z)+] at rate 1 via a finite survival polynomial, preserving atom 0.
    if z>1000:
        # For shape<=92, exp(-z) times the degree-91 polynomial is <1e-650.
        # The registered instances lie far below this regime.
        return Decimal(0)
    term=(-z).exp();value=Decimal(0)
    r=sum(coef)
    for i,w in enumerate(coef):
        value+=term*r
        r-=w;term*=z;term/=i+1
    return value/mass

@lru_cache(None)
def bound519(sales,penalty,u,hold):
    with localcontext() as ctx:
        ctx.prec=52
        m,f,conv,lower=profile(sales)
        n=len(sales);D=Decimal
        mu=D(m.numerator)/m.denominator;h=D(str(hold));p=D(penalty)/100
        U=D(str(u))
        assert U.is_finite() and U>=0 and h>0 and p>0
        all_lower=min(h,p)*D(lower.numerator)/lower.denominator
        if U==0:return tuple(map(float,(all_lower,p*mu,p*mu,0,0)))
        ell=expected_excess(U,f,n)
        jensen=h*(U-mu)+(h+p)*ell
        H=h*(U-mu)+(h+p)*expected_excess(U+mu,conv,n*n)
        # Empty state orders U at t=0. At t=1 inventory U and the
        # conditional projection is U-mu+E[(D-U)+].
        order=mu-ell
        assert 0<=order<=U+D('1e-32') and 0<all_lower<=jensen+D('1e-28') and jensen<=H+D('1e-28')
        return tuple(map(float,(all_lower,jensen,H,U,order)))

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
    if n == 519:
        assert z >= 0 and math.isfinite(z) and (b['rate'] == b['lead'] == 1)
        return m.bound519(tuple(sorted(b['observations'])), b['penalty'], z, b['h'])
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=[None]*len(d)
    values=[scalar(519,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']

    print(json.dumps(replay(x,d),default=str,allow_nan=False))
