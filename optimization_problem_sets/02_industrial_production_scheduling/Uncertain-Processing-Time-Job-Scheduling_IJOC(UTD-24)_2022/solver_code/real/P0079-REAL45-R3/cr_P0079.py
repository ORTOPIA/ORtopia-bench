from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

# Reverse serial generation on renewable resource lanes. Tighten by exact suffix MIP when necessary.
n=x['jobs'];tt=x['processing_duration_ticks'];cap=x['capacity'];w=x['consumption'];r=x['release']
I=list(range(n));P=list(map(F,x['probability']));H=x['periods'];S=range(3);assert all(y==F(1,3)for y in P)
LBs=[max(r[j]+min(d[0][j],d[1][j])for j in I)for d in tt]
lb=max(sum(LBs),max(3*r[j]+min(sum(d[k][j]for d in tt)for k in (0,1))for j in I))
best=10**10
def audit(assign,starts):
 global best
 B=[]
 for h,d in enumerate(tt):
  dif=[Counter()for _ in cap]
  for j,i in enumerate(assign):
   t=starts[h][j];assert r[j]<=t<H;dif[i][t]+=w[i][j];dif[i][t+d[i][j]]-=w[i][j]
  for i,a in enumerate(dif):
   q=0
   for k in sorted(a):q+=a[k];assert q<=cap[i]
  B.append(max(starts[h][j]+d[i][j]for j,i in enumerate(assign)))
 if sum(B)<=best:
  best=sum(B);save('min',best/3,dict(assignment=assign,starts=starts,completion=B),lb/3,best==lb,'Renewable resource scheduling, constructive packing + shared-machine suffix bound',dict(completion=B,ticks_lb_sum=lb,per_scenario_lb=LBs))
 return best==lb
def pack(deadlines,rev=True,alpha=0):
 rows=[[[0]*c for c in cap]for _ in S];assign=[0]*n;starts=[[0]*n for _ in S]
 for j in (I[::-1]if rev else I):
  def slot(i,h):
   a=rows[h][i];t=a[w[i][j]-1]
   return max(t,r[j]) if not rev else t
  def quality(i):
   vals=[slot(i,h)+tt[h][i][j]for h in S]
   return (max(vals[h]-deadlines[h]+r[j]for h in S) if rev else max(vals),sum(vals)+alpha*w[i][j]/cap[i])
  i=assign[j]=min((0,1),key=quality)
  for h in S:
   st=slot(i,h);t=st+tt[h][i][j]
   starts[h][j]=deadlines[h]-t if rev else st
   if starts[h][j]<r[j]:return False
   a=rows[h][i];a[:w[i][j]]=[t]*w[i][j];a.sort()
 return audit(assign,starts)
print('Individual LB',LBs,lb)
solved=pack([0]*3,False)
if not solved:
 for excess in range(lb-sum(LBs),min(30,best-sum(LBs))):
  for a in range(excess+1):
   for b in range(excess-a+1):
    if pack([LBs[0]+a,LBs[1]+b,LBs[2]+excess-a-b]):solved=True;break
   if solved:break
  if solved:break
if not solved:
 # A common assignment and different exact start times on the last 9 tasks give a valid relaxation.
 js=I[-9:];m=model();m.Params.OutputFlag=0
 assign=m.addVars(js,vtype='B');beta=m.addVars(3,lb={s:LBs[s]for s in S},vtype='I')
 m.setObjective(beta.sum())
 # Restrict to schedules that can improve or tie the recorded incumbent.
 M=best-sum(LBs);assert M>=0
 for s in S:
  busy=defaultdict(list)
  for j in js:
   for i in (0,1):
    a=tt[s][i][j];z={}
    for k in range(r[j],LBs[s]+M-a+1):
     z[k]=m.addVar(vtype='B')
     for time0 in range(k,k+a):busy[i,time0].append(w[i][j]*z[k])
    m.addConstr(qs(z.values())==(assign[j]if i else 1-assign[j]))
    m.addConstr(qs(z[k]*(k+a)for k in z)<=beta[s])
  for (i,k),col in busy.items():m.addConstr(qs(col)<=cap[i])
 m.Params.TimeLimit=max(.1,left()-5);m.optimize()
 if m.Status==G.OPTIMAL:
  lb=max(lb,round(m.ObjVal))
  old=read(OUT/'best.json');d=json.loads(gzip.decompress((OUT/old['file']).read_bytes()))['decisions']
  audit(d['assignment'],d['starts'])

if not read(OUT/'best.json')['proof']:
 # Resource clique certificate. Case 1: the long job runs on 0. Case 2: it runs on 1 alongside
 # some later large job (must be serialized). Case 3: all later large jobs are a clique on 0.
 j=853;Q=[k for k in I if k>j and w[0][k]*2>cap[0] and w[1][k]+w[1][j]>cap[1]]
 assert Q and len(cap)==2 and all(r[k]>=r[j] for k in Q)
 c0=sum(r[j]+t[0][j]for t in tt)
 c1=min(sum(r[j]+t[1][j]+t[1][k] for t in tt)for k in Q)
 c2=sum(max(r[j]+t[1][j],min(r[k] for k in Q)+sum(t[0][k] for k in Q))for t in tt)
 lb=max(lb,min(c0,c1,c2))
 print('clique bounds',Q,c0,c1,c2)
 old=read(OUT/'best.json');d=json.loads(gzip.decompress((OUT/old['file']).read_bytes()))['decisions']
 a=d['assignment'];st=d['starts'];a[852]=0
 for s in S:
  st[s][852]=max(r[852],st[s][848]+tt[s][0][848]);st[s][853]=r[853]
 audit(a,st)

