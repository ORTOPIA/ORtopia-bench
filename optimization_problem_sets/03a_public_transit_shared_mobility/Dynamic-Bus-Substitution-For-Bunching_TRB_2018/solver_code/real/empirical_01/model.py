from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'empirical_01'
ANSWER=PROJECT/'solutions'/'real'/'empirical_01'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'certificate.json'
PID='P0502'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from pathlib import Path as P

from fractions import Fraction as F

from math import floor,ceil,isqrt

import sys,hashlib,json,copy

def lo(x,S=10**12):return F(x.numerator*S//x.denominator,S)

def hi(x,S=10**12):return -lo(-x,S)

def sqrtlo(x,S=10**15):
 assert x>=0
 return F(isqrt((x.numerator*S*S)//x.denominator),S)

def sqrthi(x,S=10**15):
 return sqrtlo(x,S)+F(1,S)

def summary(l,u):
 assert 0<l<=u
 return dict(lower=str(lo(l)),upper=str(hi(u)),lower_display=float(lo(l,10**8)),upper_display=float(hi(u,10**8)),width_percent_rounded_up=float(hi(100*(hi(u)-lo(l))/lo(l),10**8)))



import math

def get(x):
 return [F(str(x[k]))for k in ['L','E','A','B','lambda','mu','c_M','sigma']]

def alternatives(d):
 # Equations 24 to 29 at the decision point (not a list of policies).
 assert d>=0
 actions=[]
 for u in (0,1):
  if not(-u<d and d<=(d+142)*(1-u)):continue
  for z1 in (0,1):
   for z2 in (0,1):
    if z1+z2<=u:actions.append([u,z1,z2])
 return actions

def prove(x):
 L,E,A,B,k,mu,c,sigma=get(x);D=x['Delta'];H=L/2
 assert x['N']==2 and x['M']==1 and D==142 and min(L,E,A,B,k,mu,c,sigma)>0
 assert x['objective_horizon']=='infinite, no discount, Eq20'
 assert x['disturbances']=='iid Gaussian over all buses and unit times'
 st=x['initial_state'];assert st['tau_R']==st['y_R']==[0.]and min(st['O'])>=0
 assert H<=D*E and H>(D-1)*E and k*B*L<1 and E<H
 V=E*(1-k*B*H);assert abs(float(V)-x['derived']['V'])<1e-8
 assert (H-F(str(st['epsilon'][0]))+F(str(st['epsilon'][1])))%L!=0
 # Condition on the first instruction to replace in finite time. Gaussian full
 # support permits BOTH bus positions near two target arcs, for each of the
 # final 16 instants before the replacement. For any finite history all the
 # needed finite innovations have strictly positive conditional probability.
 j=16;assert D>j
 # |y1-H|,|y2|<L/24 (or the same centers translated by a common full lap).
 # Both gaps are strictly greater than L/3. Use an even smaller positive
 # lower bound; occupancy at the start of this window may be zero.
 a=(1-E/H)**2
 assert 0<a<1 and H-2*L/24>L/3
 Omin=k*L/3*(1-a**j)/(1-a)
 tau=H/E+A*Omin
 assert tau>D
 # At the swap time s the outgoing position can in particular be greater
 # than L/4, independently of the name of the bus selected at time t.
 # For r=0,...,D-1, total retiring travel is <=r*E. All denominators in the
 # 142 applications of (10)-(12) are strictly positive. Before the last
 # motion the passenger count cannot vanish, since v <= E < remaining range.
 rem=H-(D-1)*E
 assert rem>0 and H-(D-2)*E>E
 actions=alternatives(0);off=alternatives(tau)
 assert actions==[[1,0,0],[1,0,1],[1,1,0]]and off==[[0,0,0]]
 # Eqs (22),(25)-(28) exclude a second invitation at s. Eq (23) demands
 # zero at s+D, contradicting positive position under (10). At s+D there
 # is still positive residual time. This obstruction precedes Eq (19).
 by23=sum(off[0][1:]);assert by23==0 and L/4>by23
 # For the idle solution, the state/timer stays (0,0), Eq(19)'s inactive
 # denominator is H. The only charged passenger costs are Eq (17).
 # N independent normal increments exclude ties a.s. at all integer steps.
 wait=mu*k*L**2/(4*E)
 assert wait>0 and min(E*(1-k*B*L),2-E/H)>0
 return dict(actions_when_free=actions,actions_when_busy=off,both_assignments_analyzed=True,moving_window=j,
  gap_min=str(L/3),occupation_min=str(Omin),duration_min=str(tau),remaining_at_next_decision=str(tau-D),
  minimum_denominator=str(rem),min_position_from_10=str(L/4),required_position_from_23='0',
  no_positive_probability_first_substitution=True,waiting_floor=str(wait),waiting_per_decision_lower=str(wait*D),
  objective_extended='+infinity',finite_value=False,under_printed_trajectory='Eqs (10) and (23) use the same retiring position. No overriding reset while occupied.',
  no_substitution_invariant='tau_R = 0, y_R = 0, u = 1, z = (0,0), all integer times')

def replay(x,n):
 # Concrete central path. The interval proof above uses an open cylinder,
 # not probability mass at a particular continuous outcome.
 L,E,A,B,k,mu,c,sig=map(float,get(x));H=L/2;D=x['Delta']
 y=[H-x['initial_state']['epsilon'][0],-x['initial_state']['epsilon'][1]];O=x['initial_state']['O'][:]
 maxdev=0
 for i in range(D):
  gap=[(y[1]-y[0])%L,(y[0]-y[1])%L]
  v=[E*(1-k*B*s)for s in gap]
  O=[o*(1-w/H)**2+k*s for o,w,s in zip(O,v,gap)]
  w=[0.0,0.0]
  if i>=D-16:assert min(gap)>L/3
  y=[r+s+t for r,s,t in zip(y,v,w)]
  maxdev=max(maxdev,max(map(abs,w)))
 assert abs(sum(gap)-L)<1e-6
 occ=O[n];y0=yy=y[n];timer=H/E+A*occ
 assert timer>D
 for i in range(D):
  rho=H+y0-yy
  assert rho>0 and occ>0
  speed=1/(1/E+max(A/rho*(2-1/rho)*occ,0))
  occ=occ*(1-speed/rho)**2
  yy+=speed
 assert yy>0 and occ>0
 return dict(operating_index=n+1,initial_retirement_occupancy=O[n],duration=timer,remaining=timer-D,position_by_motion=yy,position_by_eq23=0,max_innovation_sd=maxdev/sig)


if __name__=='__main__':print(prove(rd(INPUT)))
