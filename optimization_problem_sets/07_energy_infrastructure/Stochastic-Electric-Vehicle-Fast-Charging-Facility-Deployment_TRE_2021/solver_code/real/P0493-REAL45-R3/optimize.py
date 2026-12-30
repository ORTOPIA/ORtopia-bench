from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0493-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0493-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0493'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Network-independent access-time recalibration and assignment/queue relaxation for the two-spine model."""
from pathlib import Path as P
import os,json,runpy,math,hashlib,statistics
from fractions import Fraction as F
from decimal import Decimal as D,getcontext
getcontext().prec=55
def R(v):
 f=F(str(v));return D(f.numerator)/f.denominator
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,d):P(n).write_text(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n')
x=rd(INPUT);d=rd(RESULT)['decisions']
od=x['od'];p=x['parameters'];sc=x['scenarios'];j1,j2=p['branch_gates_m'];extra=x['extra_B_m']
assert (len(od),len(sc),len(x['site_branches']))==(52,32,6)
v1,v2,mu,cap=[R(p[k]) for k in ('v1','v2','rate','capacity')]
a=x['branch']['A'];b=x['branch']['B']
fast=round(3.6*((j2-j1)*a['count']+(j2-j1+extra)*b['count'])/(a['p10_seconds']*a['count']+b['p10_seconds']*b['count']))
oldpeak=max(t['kmh'] for t in sc)
speed_map={t['kmh']:t['kmh'] for t in sc}

p['common_kmh']=round(p['common_kmh']*fast/oldpeak)
points=sorted(set([j1,j2]+p['markers_m'][:4]+[o[u] for o in od for u in ('origin_m','destination_m')]))
def common(row,prop,kmh):
 total=D(0)
 for l,h in zip(points,points[1:]):
  if j1<=l<h<=j2:continue
  q=sum((w for w,o in zip(row,od) if o['origin_m']<=l and h<=o['destination_m']),D(0))
  gas=q*(1-prop)
  t=R(h-l)*60/(1000*kmh)*(1+D('.15')*(q**4+6*q**3)/cap**4)
  total+=v1*q*t+v2*D('11.063927')*gas*t*(D('.008493')*(h-l)/1000/t).exp()
 return total
limit=min(p['range_miles'])*R(p['mi_in_km'])*1000
assert R(p['alpha'])<R('.5')
required=[v['destination_m']-v['origin_m']>=limit for v in od]
assert any(required)
road=0;service=0;deviation=0
for i,t in enumerate(sc):
 row=[R(q)/60 for q in t['demand_per_hour']];prop=R(t['ev_fraction']);kmh=t['kmh']
 before=common(row,prop,kmh);after=common(row,prop,speed_map[kmh])
 t['kmh']=speed_map[kmh]
 diff=after-before;deviation+=diff
 step=d['scenarios'][i];step['travel_cost']=float(R(step['travel_cost'])+diff)
 step['objective_value']=float(R(step['travel_cost'])+R(step['queue_cost']))
 # Every traveler crosses the two gates. Nonnegative congestion only raises travel time.
 # For both types use the faster free time. The pollution exponential is at least one.
 road+=after+min(R(a['p10_seconds']),R(b['p10_seconds']))/60*(v1+v2*D('11.063927')*(1-prop))*sum(row)
 # Every EV OD whose shortest route reaches the lower support needs at least one visit,
 # independent of availability choices or normalized split. Service only (wait >= 0).
 service+=v1/mu*sum(q*prop for q,needed in zip(row,required) if needed)
investment=R(p['site'])+R(p['port'])
lb=(road+service)/len(sc)+investment
val=R(d['investment_cost'])+sum(R(q['objective_value']) for q in d['scenarios'])/len(sc)
d['objective_value']=float(val)
print(lb,val)
