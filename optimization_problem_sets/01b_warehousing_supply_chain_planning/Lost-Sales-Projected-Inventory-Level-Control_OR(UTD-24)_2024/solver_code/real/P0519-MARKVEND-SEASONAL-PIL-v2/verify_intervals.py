"""Check per-row global bounds for the published P0519 policy with GNU C++ and OpenMP."""
from pathlib import Path as P
from fractions import Fraction as F
import tempfile, math, hashlib, json, gzip, subprocess as sp
from types import SimpleNamespace
if not __debug__:
 raise RuntimeError('Run without -O')
T=P(__file__).resolve().parent
problem=T.parents[2]
raw=(problem/'data_instances/real/P0519-MARKVEND-SEASONAL-PIL-v2/instance.json').read_bytes()
candidate=json.loads((problem/'solutions/real/P0519-MARKVEND-SEASONAL-PIL-v2/bounds.json').read_bytes())
assert hashlib.sha256(raw).hexdigest()==candidate['instance_sha256']=='d261d424ec82022990e84ed992fd90e7ad162a1826373f02b5060153070889b8'
s=SimpleNamespace(x=json.loads(raw),z=candidate['decisions'])
vf=True
aux=T/'intervals.json.gz'
assert hashlib.sha256(aux.read_bytes()).hexdigest()=='dc923f9a280ed4ae7080f804a25ada31eef8bdf9abebfe9b3424623db47507b2'
items=[(tuple(sorted(r[3])),r[2],u)for r,u in zip(s.x['profiles'],s.z['levels'])]
dist=list(dict.fromkeys(items));idx={k:i for i,k in enumerate(dist)};rows=[idx[k]for k in items]
assert len(set((t,p)for t,p,u in dist))==len(dist)==6887 and len(rows)==len(s.x['profiles'])==10446
assert s.x['lead_weeks']==1 and s.x['holding_cents']==4 and s.x['erlang_rate']==2
src=T/'cert519.cpp'
if vf:
 packet=json.loads(gzip.decompress(aux.read_bytes()))
 assert packet['row_group']==rows
with tempfile.TemporaryDirectory()as tmp:
 D=P(tmp)
 with (D/'laws519.txt').open('w')as o:
  for t,p,u in dist:print(p,u,len(t),*t,file=o)
 sp.run(['g++','-fopenmp','-fno-fast-math','-ffp-contract=off','-std=c++17','-O3','-o','cert519',str(src)],cwd=D,check=True)
 if vf:
  with (D/'all519.txt').open('w')as w:
   for i,t in enumerate(packet['groups']):print(i,t['N'],0,0,t['u'],t['radius'],file=w)
 else:
  with (D/'all519.txt').open('w')as w:sp.run(['./cert519','6887','96','384'],check=True,cwd=D,stdout=w)
 params={int(q[0]):(int(q[1]),float(q[4]),float(q[5]))for q in map(str.split,(D/'all519.txt').read_text().splitlines())}
 assert len(params)==len(dist)
 raw=sp.check_output(['./cert519','replay','all519.txt','0'],cwd=D,text=True)
def floor(x):return F(math.floor(x*10**7),10**7)
def ceil(x):return -floor(-x)
groups=[None]*len(dist);gaps={}
for line in raw.splitlines():
 r=line.split();j,N=map(int,r[:2])
 assert groups[j]is None
 sales,p,_=dist[j];n=len(sales)
 Tn,u,radius=params[j];assert N==Tn and N<=768
 keep=dict(N=N,u=u,radius=radius)
 if N==0:
  assert u==0 and sum(k>0 for k in sales)*(p+400)<=400*n
  lb=ub=F(p*sum(sales),100*n)
  keep.update(exact_zero=True)
 else:
  a,b,c=[F(round(float(t)*10**8),10**8)for t in r[2:5]]
  assert 0<a<b<c<=40 and F(str(u))==b and n<=23 and max(sales)<=23 and F(sum(sales),n)<=14
  vals=[F(t)for t in r[5:]]
  L,M,R=[(floor(x)-F(1,10**7),ceil(y)+F(1,10**7))for x,y in zip(vals[::2],vals[1::2])]
  assert all(q>0 and q<=t for q,t in [L,M,R])
  keep.update(U_side=[str(a),str(c)],cost_boxes=[[str(x),str(y)] for x,y in [L,M,R]])
  assert L[0]>M[1] and R[0]>M[1],(j,u,L,M,R)
  lb=floor(M[0]-max((R[1]-M[0])*(b-a)/(c-b),(M[0]-L[1])*(b-c)/(b-a)))
  ub=M[1]
 assert 0<lb<=ub and (ub-lb)*100<lb,(j,lb,ub)
 gaps[j]=(ub-lb)/lb
 keep.update(lower=str(lb),upper=str(ub),gap_upper=math.ceil(gaps[j]*10**12)/10**12)
 groups[j]=keep
assert None not in groups
assert packet['groups']==groups
gap=max(gaps.values());u=[groups[i]['u']for i in rows]
assert candidate['decisions']['levels']==u
b=candidate['benchmark']
for n,i in enumerate(rows):
 assert b['lower_bound'][n]==groups[i]['lower']
 assert b['upper_bound'][n]==groups[i]['upper']
print(len(rows), 'rows verified. Largest relative gap using the lower endpoint:', float(gap))