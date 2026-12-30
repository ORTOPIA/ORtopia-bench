from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0523'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
from decimal import Decimal as D,localcontext

import math

def compare(x,d):
    rows=x['reviews']
    assert x['scope_v14']=='independent_stationary_bands' and set(d)=={'bands'} and len(rows)==len(d['bands'])
    with localcontext() as ctx:
        ctx.prec=60
        K,L,k,ell,hnum,hden=map(D,x['cost_v14'])
        h=hnum/hden
        assert K>0 and L>0 and k>=0 and ell>=0 and h>0
        N=D(x['window'])
        for index,((branch,date,A,B),band) in enumerate(zip(rows,d['bands'])):
            assert len(band)==4
            q,Q,S=map(lambda a:D(str(a)),band[:3])
            u,down,M=(D(v)/x['ticks_per_million']for v in x['caps'][branch])
            assert all(v.is_finite() for v in (q,Q,S)) and 0<q<=Q<S<=M and q<=u and S-Q<=down,('band bounds',index)
            mu=D(A)/N/10**8
            var=(D(B)-D(A)**2/N)/(N-1)/10**16
            assert var>0
            s=S-Q
            if mu:
                b=2*mu/var
                C=(-b*q).exp()-1
                Dd=(-b*S).exp()-(-b*Q).exp()
                denominator=s*C-q*Dd
                delta0=mu*Dd/denominator
                deltaS=mu*C/denominator
                mean=((S**2-Q**2)*C-q*q*Dd)/(2*denominator)-var/(2*mu)
                v=h*mean+mu*((L+ell*s)*C+(K+k*q)*Dd)/denominator
            else:
                den=2*S-s-q
                delta0=var/(q*den);deltaS=var/(s*den)
                mean=(3*S*S-3*S*s+s*s-q*q)/(3*den)
                v=h*mean+((K/q)+k+(L/s)+ell)*var/den
            assert delta0>0 and deltaS>0 and 0<mean<S
            # The generator identity for f(x)=x,x^2 checks both impulse signs
            # and that the recurrence uses q on inflow and Q on withdrawal.
            assert abs(mu+q*delta0-s*deltaS)<=D('1e-24')
            assert abs(var+2*mu*mean+q*q*delta0+(Q*Q-S*S)*deltaS)<=D('1e-24')
            assert abs(v-(h*mean+(K+k*q)*delta0+(L+ell*s)*deltaS))<=D('1e-24')
            if band[-1] is not None:
                supplied=D(str(band[-1]))
                assert supplied.is_finite()and abs(supplied-v)<=D('1e-9'),('cost',index)
            yield v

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
    if n == 523:
        assert len(z) == 3
        a = {'scope_v14': 'independent_stationary_bands', 'caps': {'branch': b['caps']}, 'ticks_per_million': b['ticks'], 'cost_v14': b['costs'], 'window': b['window'], 'reviews': [['branch', 0, b['A'], b['B']]]}
        return str(next(m.compare(a, dict(bands=[z + [None]]))))
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=[None]*len(d)
    values=[scalar(523,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']

    print(json.dumps(replay(x,d),default=str,allow_nan=False))
