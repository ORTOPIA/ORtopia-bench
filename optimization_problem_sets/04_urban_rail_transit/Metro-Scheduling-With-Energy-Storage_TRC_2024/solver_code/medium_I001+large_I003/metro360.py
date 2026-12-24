"""P0360 full-headway quadratic minorant and separable run-level dual.
The live upper endpoint is an explicit schedule checked using the original physics.
"""
import sys,time,os,json,hashlib
from pathlib import Path as P
import numpy as np
from scipy.linalg import solve_banded
import continuous_metro as metro
def read(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.file_digest(P(p).open('rb'),'sha256').hexdigest()
def store(p,x):
 p=P(p);f=p.with_suffix('.part');f.write_text(json.dumps(x,allow_nan=False,separators=(',',':')));f.replace(p)
proof="""Write y=departure-departure_plan, h=H+Dy, and B y for station differences of y padded by a zero origin. Then By equals the sum of run and dwell controls and their disturbances on each arriving leg, with zero run before station 0. Charge price p against the residual (control+disturbance)-By. For any p this does not change feasible cost. Minimize the resulting relaxed cost by blocks:
 1. The departure block F1 + weighted squared passenger headways - p.By is a strongly convex quadratic in y. At any trial y subtract squared gradient norm divided by four times the schedule deviation weight for a global lower bound from the supporting quadratic. Omit the nonnegative waiting backlog term.
 2. Each on-board count lies above min(cap, previous lower count times its retention plus the exogenous arrival rate times a headway floor), starting at zero; arrivals have priority only up to the available space, and backlog can only increase the boarding. Use zero for the first train's headway floor. Nonnegative auxiliary energy has duration dwell plus run, so split its lower coefficient over these two controls.
 3. At stations 0 to 8 total stored use is at most discharge times initial charge plus efficiency product times braking less direct output divided by rho. The efficiency product exceeds rho, so direct output cannot improve that combined bound. At station 9 there is no traction; its braking can be transferred only within the deceleration interval at rate rho2. Distinct acceleration intervals are disjoint by service separation. Braking at station 0 and traction at station 9 vanish. Thus each level pays at least (traction coefficient - efficiency product times braking coefficient) times the lower mass, except the last leg pays traction times lower mass minus rate times deceleration duration. The checked coefficient signs keep the direction of each bound.
 4. Complete the squares separately over each feasible run-level interval and dwell interval, keeping the least value across levels. Include both ends of each interval in this relaxation, whether or not a change to the next level actually occurs there.
 The resulting bound covers continuous controls and all allowed transfer decisions. A downward allowance of 0.02 objective units per train covers binary64 rounding for the original series and relaxed interval endpoints."""
class Service:
 def __init__(self,d):
  self.d=d;a=self.a=metro.arrays(d)
  assert d['metro_service_encoding']=='continuous_station_operations_v1'
  A,B,C,D,E,F=self.weights=d['weights']
  assert min(A,B,C,D,E,F)>0 and d['min_headway']>0
  assert d['charge_efficiency']*d['discharge_efficiency']>=d['rho1']>0
  assert min(d['rho2_kwh_per_second'],d['passenger_mass_tonnes'],d['empty_mass_tonnes'],d['passenger_auxiliary_kw'],d['auxiliary_kw'])>=0
  self.J=d['operating_trains']
  H=self.H=np.diff(a['departure_plan'],axis=1,prepend=a['previous_departures'][:,None])
  self.offset=a['dwell_disturbance'].copy();self.offset[1:]+=a['run_disturbance']
  self.offset[0]+=a['initial_arrivals']+a['dwell_plan'][0]-a['departure_plan'][0]
  self.offset[1:]+=a['departure_plan'][:-1]+a['run_plan']+a['dwell_plan'][1:]-a['departure_plan'][1:]
  b=self.b=np.full(H.shape,B,float);b[:,0]=0
  R=self.R=a['arrival_rates'];assert R.min()>=0 and R.max()<=1
  al=a['alighting_rates'];assert al.min()>=0 and al.max()<=1
  M=self.M=2*b+C*R
  self.c0=2*b*d['planned_headway']
  self.rhs0=np.diff(M*H-self.c0,axis=1,append=0)
  self.mat=np.zeros((10,3,self.J))
  self.mat[:,0,1:]=-M[:,1:];self.mat[:,2,:-1]=-M[:,1:]
  self.mat[:,1]=2*A+M;self.mat[:,1,:-1]+=M[:,1:]
  self.r0=a['run_plan']+a['run_disturbance']
  self.g0=a['dwell_plan']+a['dwell_disturbance']
  self.gmin=np.maximum(-15.,d['min_dwell']-self.g0-1e-7)
  self.fixed=-9*E*d['discharge_efficiency']*d['initial_storage_kwh']-.02*self.J
  self.aux=np.zeros_like(H)
  self.levels=[];load=0
  ratio=d['charge_efficiency']*d['discharge_efficiency']
  assert len(d['running_levels'])==9
  for s,z in enumerate(d['running_levels']):
   adds=R[s]*(d['min_headway']-1e-6);adds[0]=0
   load=np.minimum(d['capacity'],load*(1-al[s])+adds)
   mass=d['empty_mass_tonnes']+load*d['passenger_mass_tonnes']
   self.aux[s]=E*(d['auxiliary_kw']+load*d['passenger_auxiliary_kw'])/3600
   low=z['lower_time'];assert all(x<y for x,y in zip(low,low[1:]))
   levels=[]
   for j,u in enumerate(low):
    v=low[j+1]if j<len(low)-1 else 1e8
    if s==4:u,v=max(300,u),min(600,v)
    lo=np.maximum(-30.,u-self.r0[s]-1e-7);hi=np.minimum(30.,v-self.r0[s]+1e-7)
    k=z['traction_kwh_per_tonne'][j]-(ratio*z['braking_kwh_per_tonne'][j]if s!=8 else 0.)
    assert k>=0
    rate=d['rho2_kwh_per_second']*z['deceleration_seconds'][j] if s==8 else 0.
    cost=E*(k*mass-rate)
    if np.any(lo<=hi):levels.append((lo,hi,cost))
   assert levels
   self.levels.append(levels)
 def solveY(self,p):
  rhs=self.rhs0+p;rhs[:-1]-=p[1:]
  return np.stack([solve_banded((1,1),m,t,check_finite=False)for m,t in zip(self.mat,rhs)])
 def dual(self,p,y):
  assert p.shape==y.shape==self.H.shape and np.max(abs(p))<500 and np.max(abs(y))<500
  A,B,C,D,E,F=self.weights
  h=self.H+np.diff(y,axis=1,prepend=0.)
  by=np.diff(y,axis=0,prepend=0.)
  g=2*A*y-np.diff(self.M*h-self.c0,axis=1,append=0.)-p
  g[:-1]+=p[1:]
  z=A*np.sum(y*y)+B*np.sum((h[:,1:]-self.d['planned_headway'])**2)+.5*C*np.sum(self.R*h*h)-np.sum(g*g)/(4*A)
  bound=z+self.fixed+np.sum(p*(self.offset-by))+np.sum(self.aux[:-1]*(self.g0[:-1]+self.r0))
  dwellprice=p+self.aux;dw=np.clip(-dwellprice/(2*F),self.gmin,15.)
  bound+=np.sum(F*dw**2+dwellprice*dw)
  grad=self.offset-by+dw
  for s,levels in enumerate(self.levels):
   c=p[s+1]+self.aux[s];v=0.;best=np.inf
   for lo,hi,price in levels:
    run=np.clip(-c/(2*F),lo,hi)
    cost=np.where(hi>=lo,price+run*(F*run+c),np.inf)
    v=np.where(cost<best,run,v);best=np.minimum(cost,best)
   bound+=best.sum();grad[s+1]+=v
  return float(bound),grad
 def project(self,y):
  # Keep feasible headways by clipping each row against its running maximum.
  y=y.copy();S,J=y.shape
  y[0]=np.clip(y[0],self.gmin[0]+self.offset[0]+2e-7,self.offset[0]+15)
  shift=self.a['departure_plan']-np.arange(J)*(self.d['min_headway']+1e-7)
  y[0]=np.maximum.accumulate(y[0]+shift[0])-shift[0]
  for s,levels in enumerate(self.levels):
   low=np.minimum.reduce([x[0]for x in levels if np.any(x[0]<=x[1])])
   high=np.maximum.reduce([x[1]for x in levels if np.any(x[0]<=x[1])])
   y[s+1]=np.clip(y[s+1],y[s]+self.offset[s+1]+low+self.gmin[s+1]+3.e-6,y[s]+self.offset[s+1]+high+15.-3.e-6)
   y[s+1]=np.maximum.accumulate(y[s+1]+shift[s+1])-shift[s+1]
  target=np.diff(y,axis=0,prepend=0)-self.offset
  x=np.empty_like(self.r0);gw=np.empty_like(y);gw[0]=target[0]
  F=self.weights[-1]
  for s,levels in enumerate(self.levels):
   controls=target[s+1];base=controls/2+(self.aux[s+1]-self.aux[s])/(4*F)
   best=np.inf;v=0.
   for lo,hi,price in levels:
    xmin=np.maximum(lo+4e-7,controls-15+4e-7)
    xmax=np.minimum(hi-4e-7,controls-self.gmin[s+1]-4e-7)
    a=np.clip(base,xmin,xmax);b=controls-a
    z=np.where(xmin<=xmax,F*(a*a+b*b)+price+self.aux[s]*a+self.aux[s+1]*b,np.inf)
    v=np.where(z<best,a,v);best=np.minimum(z,best)
   if np.any(~np.isfinite(best)):raise ValueError('unreachable target')
   x[s]=v;gw[s+1]=controls-v
  return x,gw
def main():
 n,ip,out,sec=sys.argv[1:];root=P(os.environ['OR_ROOT']);end=float(os.environ['OR_UNTIL'])-30
 spec=read(root/'jobs.json')[n];assert n in ('P0360-medium','P0360-large')and sha(ip)==spec['sha'][0]
 model=Service(read(ip));d=model.d;a=model.a
 k=os.environ.get('OR_PREVIOUS_KEY',n+'_2')
 prev=read(root/'runs'/k/'result.json')['decision_values']
 incumbent=np.array(prev['run_adjustment']),np.array(prev['dwell_adjustment'])
 ub=metro.score(d,a,*incumbent)[0]
 p=np.zeros_like(model.H);best=-np.inf;average=np.zeros_like(model.H)
 calls=0
 def save():
  val,flow,stat=metro.score(d,a,*incumbent,keep=True)
  cand=dict(objective_value=val,decision_values=dict(encoding='continuous_metro_controls_v1',run_adjustment=incumbent[0].tolist(),dwell_adjustment=incumbent[1].tolist(),immediate_transfers=flow))
  report=metro.check(d,cand,a)
  assert report['passed'] and best<=min(report['objective_recomputed'],val)
  store('candidate.json',cand)
  np.savez('service_dual.npz',p=pstar,y=ystar)
  with np.load('service_dual.npz',allow_pickle=False)as q:lb=model.dual(q['p'],q['y'])[0]
  assert abs(lb-best)<1e-5
  store('dual_audit.json',dict(proof=proof,terms=stat,report=report,iterations=calls))
  store(out,dict(instance_sha256=spec['sha'][0],upper_bound=max(val,report['objective_recomputed'])+max(.0001,ub*1e-12),lower_bound=lb,method='Quadratic departure support and storage balance bound with separate energy-level minimization',certificate_sha256=sha('service_dual.npz')))
  print('certified',calls,lb,val,flush=True)
 for i in range(480):
  if calls and time.monotonic()>end-20:break
  y=model.solveY(p);v,g=model.dual(p,y);calls+=1
  if v>best:
   pstar,ystar=p.copy(),y.copy();best=v
  if i in (0,4,12,28,60,120,240,479):
   for f in (1.,.88,.65)if not i else (1.,):
    try:
     tx,tg=model.project(f*y);v=metro.score(d,a,tx,tg)[0]
    except ValueError:continue
    if v<ub:ub=v;incumbent=tx,tg
   if i in (0,60):save()
  average+=g*g
  p+=.81*g/np.sqrt(average+4)
 save()
if __name__=='__main__':main()

