from fractions import Fraction as F
import itertools, collections
import math
def check(d):
 K1,K2=d['capacities']
 def terms(p):return {tuple(t['powers']):F(t['coefficient']['numerator'],t['coefficient']['denominator'])for t in p['terms']}
 assert d['action_set']['formula']['op']=='and' and len(d['action_set']['formula']['args'])==4
 assert all(x['relation']=='le' for x in d['action_set']['formula']['args'])
 assert [terms(x['polynomial']) for x in d['action_set']['formula']['args']]==[{(1,0):-1},{(1,0):1,(0,0):-1},{(0,1):-1},{(0,1):1,(0,0):-1}]
 assert terms(d['reward'])=={(1,0,1,0,0):F(1,2),(0,1,1,0,0):F(1,2),(2,0,0,0,0):-F(1,8),(0,2,0,0,0):-F(1,8),(0,0,0,0,0):-F(1,8)}
 assert [terms(p) for p in d['consumption']]==[{(1,0,0,1,0):F(1,2),(0,1,0,1,0):F(1,2)},{(1,0,0,0,1):F(1,4),(0,1,0,0,1):F(1,4),(2,0,0,0,1):F(1,4),(0,2,0,0,1):F(1,4)}]
 if isinstance(d['theta'],list):states=[tuple(t)for t in d['theta']]
 else:
  st=d['stochastic'];assert d['theta']['encoding']=='A_to_H_indices_in_chronological_order'
  states=[tuple(F(v,st['parameter_denominator']) for v in st['atom_numerators'][ord(i)-65])for i in d['theta']['observations']]
 assert len(states)==d['T']
 rows=[(a,b,c,t)for (a,b,c),t in Counter(states).items()]
 assert min(min(a,b,c)for a,b,c,_ in rows)>0
 def getvalue(u):
  P=sum(t*b*(a-u*c/2)/(F(1,2)+u*c)for a,b,c,t in rows)-K1
  Q=sum(t*b*b/(F(1,2)+u*c)for a,b,c,t in rows)
  l=P/Q
  x=[(a-l*b-u*c/2)/(F(1,2)+u*c)for a,b,c,t in rows]
  return sum(t*c*(y+y*y)/2 for y,(a,b,c,t)in zip(x,rows))-K2,l,x
 lo=F('0.46');hi=F('0.48')
 assert getvalue(lo)[0]>0>getvalue(hi)[0]
 for _ in range(130):
  mid=(lo+hi)/2
  if getvalue(mid)[0]>0:lo=mid
  else:hi=mid
 val,lam,x=getvalue(hi)
 assert val<=0 and lam>0 and min(x)>0 and max(x)<1
 assert sum(t*b*y for y,(a,b,c,t)in zip(x,rows))==K1
 # Certify both endpoints and all intermediate values of lambda and x, including an exact KKT root.
 def pq(u):return sum(t*b*(a-u*c/2)/(F(1,2)+u*c)for a,b,c,t in rows)-K1,sum(t*b*b/(F(1,2)+u*c)for a,b,c,t in rows)
 lmin=pq(hi)[0]/pq(lo)[1];lmax=pq(lo)[0]/pq(hi)[1]
 assert lmin>0 and all(0<(a-lmax*b-hi*c/2)/(F(1,2)+hi*c)<=(a-lmin*b-lo*c/2)/(F(1,2)+lo*c)<1 for a,b,c,t in rows)
 v=sum(t*(a*y-y*y/4-F(1,8))for y,(a,b,c,t)in zip(x,rows))
 ub=v-hi*val
 scale=10**32;below=F(math.floor(v*scale),scale);above=F(math.ceil(ub*scale),scale)
 assert above-below<=F(1,10**30)
 return dict(lower_bound=str(below),upper_bound=str(above),mu_lo=str(lo),mu_hi=str(hi),periods=len(states),states=len(rows),
 basis='按输入的完整观测序列，逐期两个对称动作取相同值。两个资源乘子为 λ、μ 时，动作 x=(a−λb−μc/2)/(1/2+μc)。由资源一等式消去 λ，用有理数二分夹住使第二项预算取等的 μ。区间上所有动作严格在 (0,1)，两乘子为正，连续性与拉格朗日上界证明该根给出唯一全局最优。以二分右端构造可行值与对偶上界，分别向外取整。')
