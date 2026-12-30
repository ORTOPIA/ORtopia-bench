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
PID='P0486'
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

def pinned(n):
 return dict(proof_sha='1bf6cd7837ef9f4dd383fd095fed5affa9a279e92821c6d57371b52161058c86',decision_sha='9934f6ca2b445af013534e22951d95669409a9bd714d70739c4d4532351ec49f'),rd(INPUT),CANDIDATE,{'policy': '9934f6ca2b445af013534e22951d95669409a9bd714d70739c4d4532351ec49f', 'cpp': 'e51dcbccc7d57b06b39f78498b8fa83057fa0ad0ee176f7f662a125f42420214', 'interval_count': 11774, 'lower_exact': '103271908938108613894654642454141063126511843883/386526885838848000000000000000000000000000000', 'upper_exact': '1669146744748324841/6242625000000000', 'lower': 267.1791089356849, 'upper': 267.37898636364105, 'policy_shape': [11775, 34], 'fee_normalized_millionths': 66011, 'scale': 100000000000}


from decimal import Decimal as Dec,localcontext

import subprocess,numpy as np

from scipy.integrate import quad

class Milestones:
 def __init__(self):
  d,x,s,h=pinned(486)
  self.x=x;self.d=d;self.h=h;self.C=x['capacity'];self.T=x['days'];self.u=float(F(x['maximum_value']));self.b=float(F(x['b']));self.rate=float(F(x['rate']))
  self.b1=float(F(x['sales_penalty_USD']));self.b2=float(F(x['revenue_penalty']))
  self.m=tuple(zip(x['checkpoints'],x['sales_targets'],map(lambda v:float(F(v)),x['revenue_targets'])))
  self.tab=np.memmap(s,dtype='<i8',mode='r',shape=tuple(h['policy_shape']))
 def certify(self):
  x,d,h=self.x,self.d,self.h
  path=HERE/'curves.cpp';assert sha(path)==h['cpp']
  u=F(x['maximum_value']);B=F(x['b'])*10000;fee=F(x['sales_penalty_USD'])/u
  assert B.denominator==1 and fee==F(66011,1000000)
  assert x['checkpoints']==[4,7] and x['sales_targets']==[15,27] and self.T==7 and self.C==33 and F(x['rate'])==F(1682,21)
  assert F(x['null_price'])==u and F(x['revenue_penalty'])>0 and x['inverse_demand']=='U*b*(1-q)/(b+q)'
  assert h['scale']==10**11 and h['policy_shape']==[7*1682+1,self.C+1] and h['interval_count']==7*1682
  with tempfile.TemporaryDirectory() as td:
   exe=Path(td)/'verify';pref=Path(td)/'pol'
   subprocess.run(['g++','-O2','-std=c++17','-ftrapv',str(path),'-o',str(exe)],check=True)
   lo,hi,n=map(int,subprocess.check_output([str(exe),str(B),'21','33','7','1',str(fee.numerator),str(fee.denominator),str(pref)],text=True).split())
   assert n==11774 and sha(pref.with_suffix('.bin'))==d['decision_sha']
  L=F(lo,h['scale'])*u-F(x['revenue_penalty'])*sum(map(F,x['revenue_targets']))
  U=F(hi,h['scale'])*u
  assert L==F(h['lower_exact']) and U==F(h['upper_exact']) and 0<L<=U<L*F(101,100)
  return dict(lower_exact=L,upper_exact=U,lower=float(L),upper=float(U),gap=float((U-L)/L),interval_checks=4*n*self.C,cpp=str(path),cpp_sha256=h['cpp'],old_certificate_sha256=d['proof_sha'],decision='Milestones.feedback, analytic argmax on each capped shortfall interval. Binary table is a value subsolution, not a restriction on quotes.')
 def gap(self,t,j):
  a=(self.T-t)*1682;k=min(len(self.tab)-2,math.floor(a));q=a-k
  v0=self.tab[k,j]-self.tab[k,j-1];v1=self.tab[k+1,j]-self.tab[k+1,j-1]
  if k+1==3*1682 and j>self.C-15:v1+=6601100000
  return float(self.u*((1-q)*v0+q*v1)/self.h['scale'])
 def prob(self,p):
  if p<=0:return 1.
  if p>=self.u:return 0.
  return self.b*(self.u-p)/(p+self.b*self.u)
 def feedback(self,t,j,sales,R,past):
  if not j:return self.u
  g=self.gap(t,j);b=self.b;u=self.u
  short=[max(0.,z-R)for tau,xi,z in self.m if t<tau]
  edges=sorted({0.,u,*[v for v in short if v<u]})
  # On [l,h], the sale advantage is A*p+B. The only possible interior maximum is the nonnegative derivative root.
  candidates=edges.copy()
  for l,h in zip(edges,edges[1:]):
   A=1+self.b2*sum(v>l for v in short)
   B=self.b2*sum(v for v in short if v<=l)-g
   root=math.sqrt(max(0.,u*(1+b)*(b*u-B/A)))-b*u
   if l<root<h:candidates.append(root)
  return max(candidates,key=lambda p:self.prob(p)*(p-g+self.b2*sum(min(p,v) for v in short)))
 def simulate(self,rule,rng):
  past=[];R=t=loss=0.
  for end,goal,z in self.m:
   while len(past)<self.C:
    t+=rng.expovariate(self.rate)
    if t>=end:break
    # A rejected potential arrival is unobserved. Only sales and own quotes enter the event list.
    p=float(rule(t,self.C-len(past),len(past),R,tuple(past)))
    if not math.isfinite(p):raise ValueError('finite quote')
    if rng.random()<self.prob(p):
     R+=p;past.append((t,p))
   t=end
   loss+=self.b1*max(0,goal-len(past))+self.b2*max(0,z-R)
   if len(past)==self.C:
    p=float(rule(t,0,len(past),R,tuple(past)))
    if not math.isfinite(p)or self.prob(p)>0:raise ValueError('positive intensity after stockout')
  return R-loss
 def run(self):
  proof=self.certify()
  # Same inventory and time, distinct revenue histories straddling final target.
  vals=[self.feedback(5,13,20,20*q,tuple((i/5,q)for i in range(1,21))) for q in (10,15)]
  assert abs(vals[0]-vals[1])>1.e-5
  obs=dict(receipt_conditional_prices=vals,stockout_rejected=must_fail(lambda:self.simulate(lambda *args:0.,random.Random(7))),nonfinite_rejected=must_fail(lambda:self.simulate(lambda *args:math.nan,random.Random(7))),diagnostic=mc(lambda r:self.simulate(self.feedback,r),96))
  info(486,obs,proof,'全域上界及累计收入反馈策略下界。价格不另设点限制。逐路径抽测只检验接口，有理证书另行复算。')


def replay(x,d,folder):
 global CANDIDATE
 CANDIDATE=d
 if PID=='P0486':
    assert d['file']=='policy.bin' and sha(folder/'policy.bin')==d['sha256']
    CANDIDATE=folder/'policy.bin'
    z=Milestones().certify()
 else:z=Bayes().certify()
 return dict(value=None,lower=str(z['lower']),upper=str(z['upper']))

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
