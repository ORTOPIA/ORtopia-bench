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
RESULT=ANSWER/'reference_solution.json'
PID='P0500'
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



from functools import lru_cache

S=10**15

def expbox(a):
 assert 0<a<=1
 term=total=F(1)
 for i in range(1,13):
  term*=-a/i;total+=term
 return lo(total-term,S),hi(total,S)

def move(m,target,ex):
 # Monotone in the starting population.
 v,w=m;l,h=ex
 return lo(target+(v-target)*(l if v>=target else h),S),hi(target+(w-target)*(h if w>=target else l),S)

@lru_cache(None)
def mult(k):
 # Gamma(k+1/2)/(sqrt(pi)*Gamma(k))
 return F(1,2) if k==1 else mult(k-1)*F(2*k-1,2*k-2)

def policy(x):
 return dict(problem_id='P0500',time='continuous',zones=[z['id']for z in x['zones']],periods=[dict(duration=b['duration'],tau=str(F(b['duration'],min(b['demand']))),radius=[1]*len(x['zones']))for b in x['rate_profiles']])

def verify(x,u):
 assert x['norm']==x['dimension']==2 and u==policy(x)
 assert len(x['zones'])==6 and len(x['rate_profiles'])==4 and sum(b['duration']for b in x['rate_profiles'])==x['horizon_minutes']==240
 V=[F(str(z['volume']))for z in x['zones']]
 for b,h in zip(x['rate_profiles'],u['periods'],strict=True):
  L=F(h['tau']);assert 0<L<=x['horizon_minutes']
  assert len(b['demand'])==len(b['supply'])==len(V)
  assert all(0<k<=l and F(h['duration'],k)<=L for k,l in zip(b['demand'],b['supply']))
  # pi > 3, so L exceeds the maximum physical radius of every zone.
  assert all(0<v<3*L*L for v in V)
 assert all(1<=b['initial_demand']<=b['initial_supply']for b in x['zones'])
 return V

def section(x,u,parts):
 V=verify(x,u)
 m=[(F(b['initial_demand']),)*2 for b in x['zones']]
 h=[F(b['initial_supply']-b['initial_demand'])for b in x['zones']]
 run_l=run_u=F(0);epochs=[];minradiusgap=F(1000);nrelax=0
 for d,w in zip(x['rate_profiles'],u['periods'],strict=True):
  H=d['duration'];L=F(w['tau']);step=F(H,parts);exp=expbox(step/L)
  k=[F(i,H)for i in d['demand']];dh=[F(i,H)-j for i,j in zip(d['supply'],k)]
  a=sum(r/(2*v)for r,v in zip(k,V));target=[r*L for r in k]
  start_m=[tuple(map(str,i))for i in m];begin=[run_l,run_u]
  assert min(target)>=1
  for i in range(parts):
   b=e=F(0)
   for z,v in enumerate(V):
    p=move(m[z],target[z],exp);l=min(m[z][0],p[0]);g=max(m[z][1],p[1])
    assert l>0 and h[z]>=2
    # m/sqrt(m+h+1) is increasing in m. Difference h is exogenous.
    b+=lo(l*sqrtlo(1/(v*(l+h[z]+step*dh[z]+1)))/2)
    # All admissible rank mixtures lie between the two extreme ranks.
    j=ceil(g);assert g+h[z]>=j
    e+=hi(g*mult(j)*sqrthi(1/(v*(l+h[z]+F(1,2)))))
    m[z]=p;h[z]+=step*dh[z]
   if a*L*L>=b:rl=a*L+b/L
   else:rl=2*sqrtlo(a*b);nrelax+=1
   ru=a*L+e/L;assert ru>=rl
   run_l+=lo(step*rl);run_u+=hi(step*ru)
  epochs.append(dict(hour=d['local_hour'],tau=str(L),demand_start=start_m,terminal_m=[tuple(map(str,i))for i in m],terminal_n_minus_m=list(map(str,h)),rate_cost=[str(run_l-begin[0]),str(run_u-begin[1])]))
 tl,tu=(sum(2*r[j]+diff for r,diff in zip(m,h)) for j in (0,1))
 obj=summary(tl+run_l,tu+run_u)
 assert obj['width_percent_rounded_up']<1
 return dict(slices_per_hour=parts,zone_enclosures=6*4*parts,epochs=epochs,terminal=[str(tl),str(tu)],running=[str(run_l),str(run_u)],interior_tau_min_slices=nrelax,bounds=obj)


if __name__=='__main__':print(verify(rd(INPUT),policy(rd(INPUT))))
