from fractions import Fraction as F
import itertools as it
from collections import Counter
import math

def solve(instance):
 d=instance['model_data'];s=10**70
 q=F('4.75');x=y=F(47)
 assert d['objective_components'][0]['args'][0]>0 and d['objective_components'][2]['args'][0]==F('0.1')
 assert d['nodal_flow_bounds']=={'0':[4,6],'23':[-5,-q]}
 assert d['nodal_flow_bounds']['23']==[-5,-q]and d['pressure_bounds']['0'][1]==47 and len(d['arcs'])==23
 for j,a in enumerate(d['arcs']):
  assert a['tail']==j and a['head']==j+1 and d['arc_flow_bounds'][a['id']][0]<=q<=d['arc_flow_bounds'][a['id']][1]
  if a['id']in d['pipes']:
   assert a['c1']==1 and a['c2']>0
   def root(z):
    z=z*z-a['c2']*q*q
    return math.isqrt(z.numerator*s*s//z.denominator)
   x,y=F(root(x),s),F(root(y)+1,s)
  else:
   assert a['id']in d['resistors']and a['c']>0
   def red(z):return (z-a['c']*q*q/z)*s
   x,y=F(math.floor(red(x)),s),F(math.ceil(red(y)),s)
  lb,ub=d['pressure_bounds'][str(j+1)];assert 0<lb<=x<=y<=ub
 co=d['objective_components'][0]['args'][0]*q+F('4.7')
 return co-y,co-x
