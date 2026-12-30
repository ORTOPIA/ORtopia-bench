from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I013'
ANSWER=PROJECT/'solutions'/'real'/'I013'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0197'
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

import gzip
p='P0197';a,c=INPUT,RESULT
model=rd(a);pk=rd(c)
g=a.with_name(model['source_file']);assert sha(g)==model['source_sha256']
ids={v:i for i,v in enumerate(model['vertex_ids'])}
edges=set()
for line in gzip.decompress(g.read_bytes()).splitlines():
 if line and not line.startswith(b'#'):
  u,v=map(int,line.split());i,j=ids[u],ids[v];edges.add((min(i,j),max(i,j)))
assert len(edges)==model['edges']

n=len(ids);m=len(edges);M=2*m
with open('graph.txt','w')as f:
 print(n,m,file=f)
 for u,v in sorted(edges):print(u,v,file=f)
x=pk['decisions'];val=x['objective'];sd=seed(65691)
P('prior197.txt').write_text(' '.join(map(str,x['x'])))
subprocess.run(['g++','-std=c++17','-O3','-o','opt',str(HERE/'solver.cpp')],check=True)
with open('graph.txt')as f:subprocess.run(['./opt',str(sd),'1160'],stdin=f,check=True)
obj,*v=map(int,P(f'moves197_{sd}.txt').read_text().split());assert len(v)==n
vol=sum(i*j for i,j in zip(v,model['degrees']));cut=sum(v[i]!=v[j]for i,j in edges)
assert obj==(vol-m)**2-m*m+M*cut and obj<=val
x.update(x=v,objective=obj,cut=cut,volume=vol,modularity_fraction=str(F(-obj,2*m*m)),seed=sd)
z=test(p,ch,x,'candidate');assert z['passed'] and z['value']==obj
