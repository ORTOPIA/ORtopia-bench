from fractions import Fraction as F
import itertools as it
from collections import Counter
import math

def solve(d):
 assert d['fixed_capacities']=={'OR':1,'PACU':1}
 c=d['cost_parameters'];O=c['overtime_cost_per_slot'];U=c['amortized_capacity_cost_per_unit_per_day']
 L=[tuple(x['duration_slots'][k]for k in ('OR','PACU'))for x in d['patients']]
 T=d['planning_horizon']['T'];h=d['planning_horizon']['K'];a=sum(x for x,y in L);b=a+min(y for x,y in L)
 lo=sum(U.values())+max(0,a-T)*O['OR']+max(0,b-T)*O['PACU']
 for order in it.permutations(range(len(L))):
  ar=br=0
  for j in order:
   x,y=L[j];ar+=x
   if ar<br:break
   br=ar+y
  else:
   if (ar,br)==(a,b):break
 assert ar==a and br==b and br<=h
 return lo,order
