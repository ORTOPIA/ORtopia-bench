from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0471-real-contract-network-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0471-real-contract-network-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0471'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
from fractions import Fraction as F

def curve(r):
    h,l=r['H'],r['L'];high=sum(y for _,y in h);low=sum(y for _,y in l)
    assert min(high,low)>0
    for tree in (h,l):assert all(type(d) is int and d>=0 and type(n) is int and n>0 for d,n in tree)
    a=F(high,high+low);b=1-a
    seq=sorted(set([0]+[u for u,n in h+l]))
    def mean(q,t,m):return F(sum(n*min(u,q)for u,n in t))/m
    def sale(q):
        H=mean(q,h,high);L=mean(q,l,low)
        return H,L,a*H+b*L
    for q in seq:
        assert low*sum(n for u,n in h if u<=q)<=high*sum(n for u,n in l if u<=q),'conditional CDF ordering'
    return F(r['p']),F(r['c']),a,b,seq,sale

def verify_plan(z,k,d):
    p,c,a,b,seq,sale=z
    def plan(y):
        q,r,t=map(F,y);assert min(q,r,t)>=0
        S=sale(q)
        return ([(p+r)*v-t for v in S],[t-c*q-r*v for v in S])
    if d[0]=='N':
        assert len(d)==4
        u,v=plan(d[1:])
        assert u[2]>=0 and u[2]>=a*max(0,u[0])+b*max(0,u[1])-k,'N IR or IC'
        return v[2]
    assert d[0]=='F' and len(d)==7
    h,payH=plan(d[1:4]);l,payL=plan(d[4:7])
    assert h[0]>=l[0] and l[1]>=h[1] and min(h[0],l[1])>=0,'IC1,IC2,IR1,IR2'
    net=a*h[0]+b*l[1]-k
    assert net>=max(h[2],l[2],0),'IC3,IC4,IR3'
    return a*payH[0]+b*payL[1]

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
    if n == 471:
        return str(m.verify_plan(m.curve(b), F(b['forecast_cost']), z))
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=[None]*len(d)
    values=[scalar(471,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']

    print(json.dumps(replay(x,d),default=str,allow_nan=False))
