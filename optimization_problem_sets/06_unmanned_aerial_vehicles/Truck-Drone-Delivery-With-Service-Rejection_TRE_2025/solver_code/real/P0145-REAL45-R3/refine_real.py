from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0145-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0145-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0145'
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
def p0145(x,c):
 T=x['truck_time'];A=x['drone_time'];D=x['demand'];al=x['alpha'];b=x['beta'];H=x['deadline']
 assert [x[k]for k in 'truck_cost drone_cost truck_capacity drone_capacity endurance'.split()]==[32,96,64926,4700,3760]
 U=range(1,53);path=c['route'];at={f['launch']:f for f in c['flights']};s=[0]*54;seq=[]
 for i,j in enumerate(path[:-1]):
  if j in at:
   f=at[j];k=f['customer'];s[k]=path.index(f['recover'])-i-1;seq.append(-k)
  seq.append(path[i+1])
 seq.extend(c['rejected'])
 raw=sum(T+A,[])+sum(([D[str(j)],al[str(j)],b[str(j)],H[str(j)],s[j]]for j in U),[])+seq

 return raw
def recover(x,v,y):
 T=x["truck_time"];A=x["drone_time"];D=x["demand"]
 seq,s=y[:53],y[53:];t=0;i=0;k=None;z=[0];times=[0];flight=[];wait={};load=0
 for pos,j in enumerate(seq):
  if j<0:
   assert not k;k=-j;mp=s[k];start=i;arrival=t+A[i][k];load+=D[str(k)];continue
  nxt=t+T[i][j]
  if k:
   if not mp or j==53 or seq[pos+1]<0:
    nxt=max(nxt,arrival+A[k][j]);flight.append(dict(launch=start,recover=j,customer=k,delivery_time=arrival));k=None
   else:mp-=1
  wait[str(j)]=nxt-t-T[i][j];t=nxt;times.append(t);z.append(j);i=j
  if j==53:break
  load+=D[str(j)]
 out=dict(route=z,times=times,waiting=wait,used=1,load=load,flights=flight,rejected=list(map(abs,seq[pos+1:])))
 return out
q=R/p;os.chdir(q)
subprocess.run(['g++','-O3','-std=c++17',str(HERE/'opt.cpp'),'-o','opt'],check=True)
args=' '.join(map(str,p0145(x,c)))
(q/'inputs.txt').write_text(args)
def run(seed):
 with open(f'{seed}.log','w') as log:
  record=subprocess.check_output(['./opt',str(seed)],input=args,text=True,stderr=log)
 v,*y=map(int,record.split())
 out=recover(x,v,y)
 a=test(p,ch,out,'multi'+str(seed))
 assert a['passed']and a['value']==v
 print(seed,v,flush=True)

for h in range(6):run(seed(1410306)+h)
