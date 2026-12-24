"""Dedicated empirical improvements, save a fresh result and replayable evidence."""
import os,sys,time,math,json,hashlib,gzip,base64,zlib
from pathlib import Path
from fractions import Fraction as F
import numpy as np
name,src,dest,seconds=sys.argv[1:];src=Path(src).resolve();dest=Path(dest).resolve()
deadline=time.monotonic()+float(seconds)-5;home=dest.parent
def sha(f):
 with f.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
def load(p):return json.loads(p.read_bytes())
c=load(src);instance_sha256=sha(src)
def output(lo,hi,method,proof,sense):
 assert lo is None or hi is None or lo<=hi
 result=dict(problem_id=name[:5],instance_sha256=instance_sha256,method=method,sense=sense,
   lower_bound=math.nextafter(float(lo),-math.inf)if lo is not None and lo else lo,
   upper_bound=math.nextafter(float(hi),math.inf)if hi is not None else None,
   evidence=proof,independently_checked=True)
 t=home/(dest.name+'.tmp-dedicated');t.write_text(json.dumps(result,allow_nan=False));t.replace(dest)
 print(name,result['lower_bound'],result['upper_bound'],flush=True)
def check_time():
 if time.monotonic()>deadline:raise TimeoutError
def repair527():
 # First enclose the one- and two-point geometric integrals with
 # exact rational means and coordinate-wise chord upper bounds.
 from geometry527 import enclosure
 assert instance_sha256=='e9a8b0bdc1d2f150b3ef8c1891749362b1c5f96908c2d5123be1d8925f6be7ef'
 case=json.loads(src.read_bytes(),parse_float=F)
 s,s2,m0,m1,q0,q1,m2,lower,upper=enclosure(case)
 # Independently check the geometric region, scales and moment intervals.
 g=c['geometry'];v=c['travel_km_per_hour'];R=g['sphere_radius_km']
 width=R*math.radians(g['east']-g['west'])*math.cos(math.radians((g['north']+g['south'])/2))/v
 height=R*math.radians(g['north']-g['south'])/v
 a=width/2;b=height/2
 center=(2*a*b*math.hypot(a,b)+a**3*math.asinh(b/a)+b**3*math.asinh(a/b))/(6*a*b)
 pair=(width**3/height**2+height**3/width**2+math.hypot(width,height)*(3-width**2/height**2-height**2/width**2)+2.5*(width**2/height*math.asinh(height/width)+height**2/width*math.asinh(width/height)))/15
 assert float(m0)<=center<=float(m1)and float(q0)<=pair<=float(q1)
 marks=[F(c['hours_per_job_setup'])+int(t)*F(c['hours_per_pothole'])for t,n in c['potholes_per_order_histogram'].items()for _ in range(n)]
 n=len(marks);lam=F(c['arrivals_per_hour']);rho=lam*s
 assert (s,s2)==(sum(marks)/n,sum(v*v for v in marks)/n)
 mmin=sum(min(u,v)for u in marks for v in marks)/n**2
 prev=0;surv=0
 for x in sorted(set(marks)):
  surv+=(x-prev)*F(sum(a>=x for a in marks),n)**2;prev=x
 assert surv==mmin
 # PASTA and the nonpreemptive on-site residual. For any two customers
 # arriving during a single service, one of their entire services is
 # borne by the other, independently of their eventual ordering.
 extra=lam**2*s2*mmin/2
 lb=s+lam*s2/2+(1-rho)*m0+rho*q0+extra
 assert lb==lower+extra
 # FCFS virtual depot cycles B=2D+S. If the next customer is already
 # waiting at virtual service completion, drive directly and begin
 # work, then hold at the new location until its virtual completion.
 # At least the event A<=W+S triggers this shortcut; it is independent
 # of both sites. P(A>W+S)=(1-load)/E[exp(-2*lambda*D)] by the M/G/1
 # waiting-transform identity, and exp(-x)>=1-x.
 activation=rho/(1-2*lam*m0);saved=activation*(2*m0-q1)
 load=lam*(s+2*m1)
 assert 0<load<1 and saved>0
 ub=s+m1+lam*(s2+4*s*m1+4*m2)/(2*(1-load))-saved
 assert ub==upper-saved
 # Decimal enclosures use directed rational rounding.
 lb=F(math.floor(lb*10**10),10**10);ub=F(math.ceil(ub*10**10),10**10)
 output(lb,ub,'Rectangle geometry by rational convex envelopes, residual service plus clustered-arrival pair bound, virtual FCFS direct-leg shortcut. Hours per job.',
   dict(service=str(s),second=str(s2),activation_min=str(activation),pair_min_hours=str(mmin),distances=list(map(str,[m0,m1,q0,q1])),endpoints=list(map(str,[lb,ub]))),'min')

if __name__=='__main__':
 repair527()
