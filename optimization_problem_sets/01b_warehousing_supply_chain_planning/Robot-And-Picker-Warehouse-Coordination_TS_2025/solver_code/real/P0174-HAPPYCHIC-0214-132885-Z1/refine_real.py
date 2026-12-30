from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0174-HAPPYCHIC-0214-132885-Z1'
ANSWER=PROJECT/'solutions'/'real'/'P0174-HAPPYCHIC-0214-132885-Z1'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0174'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import time, tempfile, importlib.util, random, traceback, subprocess
from collections import Counter,defaultdict
R=P.cwd()
p=PID
(R/p).mkdir(exist_ok=True)
os.environ['ORTOPIA_EMPIRICAL_DIR']=str(DATA)
sys.path.insert(0,str(PROJECT/'feasibility_checker'))
spec=importlib.util.spec_from_file_location('empirical',PROJECT/'feasibility_checker/empirical.py')
ch=importlib.util.module_from_spec(spec);sys.modules[spec.name]=ch;spec.loader.exec_module(ch)
x=rd(INPUT);c=rd(RESULT)['decisions']
def put(f,d):P(f).write_text(json.dumps(d,default=lambda x:x.item()if hasattr(x,'item')else str(x),allow_nan=False)+'\n')
def test(p,ch,cand,tag):
 out=rd(RESULT);out.pop('benchmark',None);out['decisions']=cand
 f=R/p/(tag+'.json');put(f,out)
 with tempfile.TemporaryDirectory(dir=R/p)as tmp:res=ch.check(p,INPUT,f,P(tmp))
 put(R/p/(tag+'-replay.json'),res)
 return res
def seed(n):return int(os.environ.get('SEARCH_SEED',n))
import subprocess as sp
import numpy as np
z=c;N=len(x['orders']);S=len(x['shelves']);H=x['handling_ticks_per_positive_sku']
idx={k:i+1 for i,k in enumerate(x['shelves'])};idx[x['start']]=0;idx[x['end']]=S+1
D=np.full((S+2,S+2),-1,dtype=np.int64)
for line in INPUT.with_name('wave.txt').read_text(encoding='latin1').split('//LocStart LocEnd ShortestPath')[1].split('//Location coordinates')[0].splitlines():
 if line.strip():
  a,b,w=map(int,line.split())
  if a in idx and b in idx:D[idx[a],idx[b]]=w

from collections import defaultdict
import random
Picks=20;Robots=22
V=[[]for _ in range(S+1)]
jobs=[[]for _ in range(23)]
work=defaultdict(int)
for k in z:
 if k.startswith('mu['):
  a,b,c=k[3:-1].split(',');r=int(a[1:]);j=int(b[1:]);work[r,j]+=660
tail={}
for r in range(1,23):
 q=0;l=S+1
 for j in range(S,0,-1):
  if work[r,j]:
   q+=work[r,j]+int(D[j,l]);tail[r,j]=q
   V[j].append(r);jobs[r].append(j);l=j
 jobs[r].reverse()
D=D.tolist()

def data174(file):
 seed=z
 with open(file,'w')as o:
  for row in D:print(*row,file=o)
  for r in range(Robots+1):print(*[work[r,j] for j in range(S+1)],file=o)
  for j in range(1,S+1):
   a=next(i-1 for i in range(1,21)if f'gamma[P{i},S{j}]'in seed)
   order=sorted(V[j],key=lambda r: seed[f'sigma_order[S{j},R{r}]'])
   print(a,len(order),*order,file=o)
  for i in range(1,N+1):
   rec=x['orders'][str(i)]['lines']
   size=[sum(q*x['products'][k][l]for k,q in rec.items())for l in (1,2)]
   print(*size,len(rec),*[f"{k} {idx[x['products'][k][0]]}"for k in rec],file=o)
def make(lines):
 clock=[0]*23;pos=[0]*23;tp=[0]*20;loc=[0]*20;ph=[[]for _ in range(20)]
 sol={k:v for k,v in z.items()if k.startswith(('alpha[','beta[','quantity[','mu[','delta[','delta_order['))}
 for j,line in enumerate(lines,1):
  i,*seq=map(int,line.split());assert sorted(seq)==sorted(V[j])and 0<=i<20
  now=tp[i]+D[loc[i]][j];ph[i].append((j,now));last='__start'
  for h,r in enumerate(seq,1):
   at=clock[r]+D[pos[r]][j];pos[r]=j;now=max(now,at)
   sol[f'epsilon[R{r},S{j}]']=at;sol[f'rho[R{r},S{j}]']=now
   sol[f'sigma[S{j},{last},R{r}]']=1;sol[f'sigma_order[S{j},R{r}]']=h;last=f'R{r}'
   now+=work[r,j];clock[r]=now
  sol[f'sigma[S{j},{last},__end]']=1;sol[f'sigma_order[S{j},__end]']=len(seq)+1
  tp[i]=now;loc[i]=j
 assert j==S
 end=[clock[r]+D[pos[r]][S+1]for r in range(1,23)]
 for r,t in enumerate(end,1):sol[f'epsilon[R{r},__end]']=t
 sol['makespan']=max(end)
 for i,pick in enumerate(sorted(range(Picks),key=lambda p:sum(j for j,_ in ph[p])),1):
  name=f'P{i}';last='__start'
  for h,(j,t)in enumerate(ph[pick],1):
   sol[f'gamma[{name},S{j}]']=1;sol[f'theta[{name},S{j}]']=t;sol[f'varepsilon[{name},{last},S{j}]']=1;sol[f'varepsilon_order[{name},S{j}]']=h;last=f'S{j}'
  sol[f'varepsilon[{name},{last},__end]']=1;sol[f'varepsilon_order[{name},__end]']=len(ph[pick])+1
  sol[f'theta[{name},__end]']=tp[pick]+D[loc[pick]][S+1]
 return sol


d=R/p;data174(d/'robot174.dat')
with (d/'route174.out').open('w')as f:
 for j in range(1,S+1):
  a=next(i-1 for i in range(1,21)if f'gamma[P{i},S{j}]'in z)
  print(a,*sorted(V[j],key=lambda r:z[f'sigma_order[S{j},R{r}]']),file=f)
sp.run(['g++','-O3','-fopenmp','-std=c++17',str(HERE/'series.cpp'),'-o','series'],cwd=d,check=True)
start=time.monotonic()
best=rd(RESULT)['benchmark']['value']
for j in range(38):
 if time.monotonic()-start>1330:break
 os.environ['ORT_SEED']=str(seed(5848390)+1373*j);os.environ['ORT_HEAT']=str([24,31,38,8,15,22][j%6])
 s=d/f'newwarm{j}.txt';s.write_bytes((d/'route174.out').read_bytes())
 sp.run(['./series','search','3',str(1800000+200000*(j%3)),s.name],cwd=d,check=True)
 out=make((d/'route174.out').read_text().splitlines());y=test(p,ch,out,'refine'+str(j))
 assert y['passed'] and y['value']<=best
 best=y['value'];(d/'best.route').write_bytes((d/'route174.out').read_bytes());print('checked',j,best,round(time.monotonic()-start),flush=True)
