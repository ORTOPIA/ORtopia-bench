"""Enumerate aggregate staffing decisions with exact Lagrangian lower bounds.
All arithmetic in this module is integer cents (or half units of forecast budget).
"""
from collections import Counter
from itertools import product
def data25(x):
 n=len(x['people']); k=len(x['center']);d=x['delta']
 assert d==[1,0,0,1,1,1,1,1,2,1,1] and n==101 and k==11
 assert x['costs']==dict(called=500,unused=300,overtime=375,idle=250)and x['slope']==x['shift']==800
 assert x['budget']==[3923,800] and 2*x['budget'][0]//x['budget'][1]==9
 return n,k,d
def demand(x):
 n,k,d=data25(x)
 return {tuple(a+b for a,b in zip(x['center'],v)) for v in product(*(range(-j,j+1)for j in d))if sum(abs(t)*(2//j)for t,j in zip(v,d) if j)<=9}
def proof_lb(x,limit,only_m=None):
 n,k,d=data25(x)
 # Any subset of nonnegative multipliers gives a valid proof.
 prices=[0,280000,40750,50625,129125,152875,240000]
 def table(i,a):
  l=x['lower_at_center'][i];u=x['upper_at_center'][i];d0=d[i]
  fs=[]
  for delta in range(-d0,d0+1):
   vals=[max((u+800*delta-800*j)*375,(800*j-l-800*delta)*250)+(20000+a)*j for j in range(n+1)]
   for j in range(n-1,-1,-1):vals[j]=min(vals[j],vals[j+1])
   fs.append(vals)
  return [(r[d0],max(r)-r[d0],max(r[1:4])-r[d0]if i==8 else 0)for r in zip(*fs)]
 tables=[[table(i,a)for i in range(k)]for a in prices]
 def worst(g,r):
  V=[t[j]for t,j in zip(g,r)]
  gains=sorted((b for i,(_,b,_) in enumerate(V)if i!=8),reverse=True)
  return sum(q[0]for q in V)+sum(gains[:3])+max(gains[3]+V[8][2],V[8][1])
 # At site 8 a +/-1 step costs one half and a +/-2 step costs one. Others cost one.
 z=[0]*k;table0=[worst(g,z)for g in tables]
 stats=Counter()
 def test(r,m,total):
  stats['partial_tests']+=1
  return max_one(r,m,total)>=limit
 def max_one(r,m,total):
  v=-10**12
  for a,g in zip(prices,tables):
   q=worst(g,r)+(30000-a)*m-(20000+a)*total
   if q>=limit:return q
   if q>v:v=q
  return v
 def visit(m,total):
  stats['totals']+=1
  if any(t+(30000-a)*m-(20000+a)*total>=limit for t,a in zip(table0,prices)):return
  r=[0]*k
  upper=[]
  for idx in range(k):
   lo=0;hi=total+1
   while hi-lo>1:
    mid=(lo+hi)//2;r[idx]=mid
    if test(r,m,total):hi=mid
    else:lo=mid
   upper.append(lo);r[idx]=0
  if sum(upper)<total:return
  stats['totals_left']+=1
  seq=sorted(range(k),key=lambda i:-upper[i]);room=[sum(upper[j] for j in seq[h+1:]) for h in range(k)]
  def dfs(h,remaining):
   if h==k:
    assert remaining==0
    stats['survivors']+=1
    return (m,r[:])
   j=seq[h]
   for val in range(max(0,remaining-room[h]),min(upper[j],remaining)+1):
    r[j]=val
    if test(r,m,total):break
    res=dfs(h+1,remaining-val)
    if res:return res
   r[j]=0
  return dfs(0,total)
 for m in range(n+1)if only_m is None else [only_m]:
  for total in range(n-m+1):
   res=visit(m,total)
   if res:return dict(passed=False,unresolved=res,stats=dict(stats))
 return dict(passed=True,lower_cents=limit,m=only_m,stats=dict(stats),prices=prices)
