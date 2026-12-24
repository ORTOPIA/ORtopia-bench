from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

n=x['n'];T=x['T'];D=x['demand'];Q=x['Q'];L=x['L'];t=x['theta'];tau=x['tau']
assert x['terminal']==x['intercept']==0 and x['rho']==1
a={}
for k in range(1,Q//min(D)+1):
 for subset in combinations(range(1,n+1),k):
  if sum(D[i-1] for i in subset)>Q:continue
  def cost(route):
   edges=list(zip((0,)+route,route))
   return sum(max(0,sum(m[i][j]for i,j in edges)-tau)for m in t)
  score,r=min((cost(r),r)for r in permutations(subset))
  mask=sum(1<<(i-1)for i in r);a[mask]=(score,r)
choices=[[mask for mask in a if mask>>i&1]for i in range(n)]
@functools.lru_cache(None)
def dp(s,k):
 if not s:return 0,()
 if k<=0 or s.bit_count()>k*3:return 10**15,()
 i=(s&-s).bit_length()-1
 return min((a[r][0]+g,(r,)+v) for r in choices[i] if s&r==r for g,v in [dp(s^r,k-1)])
score,sel=dp((1<<n)-1,L)
routes=sorted([a[r][1]for r in sel],key=len,reverse=True)
assert len(routes)<=L and sorted(itertools.chain(*routes))==list(range(1,n+1))
assert score==sum(cost(r) for r in routes)
save('min',score/(T+1),dict(routes=routes+[[]]*(L-len(routes))),score/(T+1),True,'Exact integer enumeration of all feasible nonempty routes and subset partition DP',dict(total_positive_excess=score,denominator=T+1,route_sets=len(a),states=dp.cache_info().currsize))
