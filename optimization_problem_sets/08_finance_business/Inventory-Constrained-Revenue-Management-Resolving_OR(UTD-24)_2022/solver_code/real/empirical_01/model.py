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
PID='P0515'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from pathlib import Path

from fractions import Fraction as F

import os,json,math,hashlib,random,sys,importlib.util,statistics,tempfile

from collections import Counter,defaultdict

from dataclasses import dataclass

def save(p,d):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(d,ensure_ascii=False,allow_nan=False,default=str,indent=1)+'\n');tmp.replace(p)

def num(x):
 if isinstance(x,F):return x
 if type(x)not in (str,int,float):raise ValueError('scalar')
 return F(str(x))

def inside(x,l,r=None):
 v=num(x)
 if v<l or (r is not None and v>r):raise ValueError('action outside original domain')
 return v

def must_fail(fn):
 try:fn()
 except (ValueError,TypeError,IndexError,KeyError,AssertionError,AttributeError):return True
 raise AssertionError('invalid policy passed')

def mc(draw,n=512,seed=510948):
 rng=random.Random(seed)
 vals=[float(draw(rng))for _ in range(n)]
 return dict(n=n,seed=seed,mean=statistics.fmean(vals),se=statistics.stdev(vals)/math.sqrt(n),scope='Monte Carlo diagnostic only, not a certificate')


ROOT=HERE
def source(n):return dict(input_path=INPUT,input_sha=sha(INPUT)),rd(INPUT),rd(RESULT)
def pricing515(x,policy,rng):
 items=x['items'];states=tuple(F(o['stock'])for o in items);pay=0
 options=[(F(str(o['fit']['intercept'])),F(str(o['fit']['decrease'])),F(o['width_to_mean']),*map(F,o['price_range'])) for o in items]
 for t in range(1,x['periods']+1):
  quote=tuple(policy(t,states))
  if len(quote)!=len(items):raise ValueError('missing product')
  shock=F(rng.getrandbits(53),2**52)-1;nextstate=[]
  for q,stock,(b,a,r,l,u)in zip(quote,states,options):
   p=inside(q,l,u);d=(b-a*p)*(1+r*shock);assert d>=0
   sold=min(d,stock);pay+=p*sold;nextstate.append(stock-sold)
  states=tuple(nextstate)
 return pay


import numpy as np,subprocess
def build():
 d,x,s=source(515);p=WORK

 assert sys.byteorder=='little'
 T=x['periods'];src=ROOT/'policy515.cpp';L=U=F();files=[];rules=[]
 with tempfile.TemporaryDirectory()as td:
  prog=Path(td)/'pol'
  subprocess.run(['g++','-std=c++17','-O3','-ftrapv',str(src),'-o',str(prog)],check=True)
  for i,item in enumerate(x['items']):
   a=num(item['fit']['intercept']);b=num(item['fit']['decrease']);w=F(item['width_to_mean'])
   stock=F(item['stock']);lo,hi=map(F,item['price_range'])
   lower=max(1,math.ceil((a-b*hi)*10**4));upper=math.floor(min(a-b*lo,a/2)*10**4)
   assert lo<=(a-F(upper,10000))/b<=(a-F(lower,10000))/b<=hi and 0<w<1 and a-b*hi>=0
   n=math.floor(stock*200)
   vals=[a*10**6,b*10**6,w*10**6,n,lower,upper,T]
   assert all(v==int(v)for v in vals)
   f=p/f'feedback_{i}.bin'
   v,k,r=map(int,subprocess.check_output([str(prog),*map(str,vals),str(f)],text=True).split())
   assert r==(n+1)*T
   V=np.memmap(f,dtype='<i4',mode='r',shape=(T,n+1))
   assert lower<=int(V.min())<=int(V.max())<=upper
   # The analytic upper bound imposes no mesh on either prices or inventory.
   m=min(a/2,stock/T,a-b*lo)
   ub=T*(a-m)*m/b
   lb=F(v,10**8)
   assert lb<=ub
   L+=lb;U+=ub
   files.append(dict(item=item['fit']['brand'],file=f.name,sha256=sha(f),dtype='<i4',shape=V.shape,checked_states=r,propagated=k,lower=lb,fluid_upper=ub))
   rules.append((V,a,b))
 def policy(t,states):
  return [(a-F(int(V[T-t,math.floor(q*200)]),10**4))/b for q,(V,a,b) in zip(states,rules)]
 assert policy(24,(1,1))!=policy(24,(50,50))

 return files,L,U
def replay(x,d,folder):
 global WORK
 with tempfile.TemporaryDirectory() as td:
  WORK=Path(td);rows,L,U=build()
  assert len(rows)==len(d['files'])
  for a,b in zip(rows,d['files']):
   assert a['file']==b['file'] and a['sha256']==b['sha256']==sha(folder/a['file'])
  return dict(value=None,lower=str(L),upper=str(U))

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
