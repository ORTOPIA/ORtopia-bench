from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0006-Mediterranean-Harvest'
ANSWER=PROJECT/'solutions'/'real'/'P0006-Mediterranean-Harvest'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0006'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import itertools,collections
x=json.loads(INPUT.read_bytes(),parse_float=F)
B=x['B'];C=x['crops'];n=len(C)
assert len(B)==2 and n==9
def split(c,b):
 return [tuple([c['level_ha'][j][b>>j&1][0],min(x['b'][j],c['level_ha'][j][b>>j&1][1])])for j in (0,1)]
def profit(c,b,a,t):
 w=c['weights'][b]
 return -c['per_kha'][0]*a-c['per_kha'][1]*t+sum(h*(c['O']*z+(c['P']-c['O'])*min(z,1000*dem))for h,(u,v),dem in zip(w,c['kg'],c['D'],strict=True)for z in [u*a+v*t])/sum(w)
def pts(c,b):
 (ax,bx),(ay,by)=split(c,b)
 assert ax<=bx and ay<=by and c['P']>=c['O']>=0 and min(c['weights'][b])>=0 and sum(c['weights'][b])>0
 # A single assignment of continuous production must also admit all inactive recourse balances.
 for r,(u,v)in enumerate(c['kg']):
  assert u>=0 and v>=0 and 1000*c['D'][r]>=0 and c['N'][r]>=max(0,u*bx+v*by-1000*c['D'][r])
 lines=[(1,0,ax),(1,0,bx),(0,1,ay),(0,1,by)]+[(u,v,1000*z)for (u,v),z in zip(c['kg'],c['D'])]
 xy=set()
 for (u,v,z),(i,j,k)in itertools.combinations(lines,2):
  det=u*j-v*i
  if not det:continue
  a=F(z*j-v*k,det);t=F(u*k-z*i,det)
  if ax<=a<=bx and ay<=t<=by:xy.add((a,t))
 assert len(xy)>=4
 return [(a,t,profit(c,b,a,t),b)for a,t in sorted(xy)]
Pset=[[pts(c,b)for b in range(4)]for c in C]
root=tuple(tuple(range(4))for _ in C)
def score(plan):
 assert len(plan)==n
 assert all(sum(y[1][j]for y in plan)<=B[j]for j in (0,1))
 v=F(0)
 for c,(b,(a,t))in zip(C,plan):
  assert 0<=b<4 and all(l<=z<=u for (l,u),z in zip(split(c,b),[a,t]))
  v+=profit(c,b,a,t)
 return v
def allowed(S):return [[v for b in S[i]for v in C0[b]]for i,C0 in enumerate(Pset)]
def dual(V,r,t):
 assert r>=0 and t>=0
 return r*B[0]+t*B[1]+sum(max(value-r*a-t*z for a,z,value,b in choices)for choices in V)
def solve2(eqs):
 for (u,v,z),(i,j,k)in itertools.combinations(eqs,2):
  if u*j!=v*i:return F(z*j-v*k,u*j-v*i),F(u*k-z*i,u*j-v*i)
 return None
def relax(S):
 from scipy.optimize import linprog
 import numpy as np
 V=allowed(S);flat=[(i,a,t,z,b)for i,P0 in enumerate(V)for a,t,z,b in P0]
 M=np.zeros((n+2,len(flat)));c=np.zeros(len(flat))
 for j,(i,a,t,z,b)in enumerate(flat):M[i,j]=1;M[n:,j]=float(a)/1e6,float(t)/1e6;c[j]=-float(z)/1e12
 res=linprog(c,A_ub=M[n:],b_ub=np.array(B)/1e6,A_eq=M[:n],b_eq=np.ones(n),method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 if res.status==2:return None
 assert res.success,res.message
 choices=[[]for _ in C]
 for h,(i,a,t,z,b) in zip(res.x,flat):
  if h>1e-9:choices[i].append((a,t,z,b))
 assert all(choices)
 eqs=[(1-j,j,0)for j in (0,1)if abs(res.ineqlin.marginals[j])<1e-12]
 mix=[];base=[p[0]for p in choices]
 for i,vs in enumerate(choices):
  for a,t,z,b in vs[1:]:
   u,v,y,_=vs[0]
   eqs.append((a-u,t-v,z-y));mix.append((i,a-u,t-v))
 prices=solve2(eqs)
 if prices is None or min(prices)<0:prices=tuple(max(F(0),F(str(-v*1e6))) for v in res.ineqlin.marginals)
 bound=dual(V,*prices)
 plan=None
 if all(len(set(s[-1]for s in vs))==1 for vs in choices):
  room=[B[j]-sum(v[j]for v in base)for j in (0,1)]
  if not mix:coeff=[]
  elif len(mix)==1:
   m=mix[0];coeff=[F(room[j],m[j+1])for j in (0,1) if prices[j]>0 and m[j+1]!=0][:1]
  elif len(mix)==2:coeff=solve2([(mix[0][1],mix[1][1],room[0]),(mix[0][2],mix[1][2],room[1])])
  else:raise ValueError(mix)
  if coeff is not None and len(coeff)==len(mix):
   plan=[[b,[a,t]]for a,t,z,b in base]
   for h,(i,u,v)in zip(coeff,mix):plan[i][1][0]+=h*u;plan[i][1][1]+=h*v
   assert score(plan)<=bound
 return bound,prices,plan,choices
def branch(S,i,b):
 assert b in S[i]and len(S[i])>1
 return [S[:i]+(s,)+S[i+1:]for s in [(b,),tuple(k for k in S[i]if k!=b)]]
def explore(S):
 global best,win,visited
 visited+=1;r=relax(S)
 if r is None:
  lo=[sum(min(split(c,b)[j][0]for b in S[i])for i,c in enumerate(C)) for j in (0,1)]
  if any(lo[j]>B[j]for j in (0,1)):return {'empty':True}
  split_i=next(i for i,s in enumerate(S)if len(s)>1);b=S[split_i][0]
 else:
  upper,prices,plan,choices=r
  if plan and score(plan)>best:best=score(plan);win=plan;print('improved',float(best),'at',visited,flush=True)
  if upper<=best:return {'prices':list(map(str,prices))}
  possible=[i for i,vs in enumerate(choices)if len({u[-1]for u in vs})>1]
  if not possible:raise ValueError((float(upper-best),plan,prices))
  split_i=possible[0];b=choices[split_i][0][-1]
 return dict(i=split_i,b=b,children=[explore(child)for child in branch(S,split_i,b)])
def verify(tree,S):
 if 'empty'in tree:
  assert any(sum(min(split(c,b)[j][0]for b in S[i])for i,c in enumerate(C))>B[j]for j in (0,1))
  return 0,1,math.prod(map(len,S))
 if 'prices'in tree:
  assert len(tree['prices'])==2
  upper=dual(allowed(S),*map(F,tree['prices']))
  assert upper<=best
  return 1,0,math.prod(map(len,S))
 results=[verify(t,s)for t,s in zip(tree['children'],branch(S,tree['i'],tree['b']),strict=True)]
 return tuple(map(sum,zip(*results)))

seed=tuple((i,)for i,_ in rd(RESULT)['decisions']['plan'])
win=relax(seed)[2];best=score(win);visited=0
tree=explore(root)
assert verify(tree,root)[-1]==262144
print(json.dumps(dict(plan=[[i,list(map(str,y))]for i,y in win],value=str(best))))
