from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0360-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0360-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0360'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Solve a global convex service-time relaxation, replay physical energy, certify via a box tangent."""
from pathlib import Path as P
import os,hashlib,json,runpy
import numpy as np
import scipy.sparse as sp
import clarabel
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):P(n).write_text(json.dumps(v,sort_keys=True,ensure_ascii=False,allow_nan=False)+'\n')
r=DATA
I=json.load(INPUT.open());S=10;J=573;N=S*J;V=(2*S-1)*J
assert I['operating_trains']==J
def arr(k):return np.array(I[k],float)
origin=arr('initial_arrivals');prev=arr('previous_departures');plan=arr('departure_plan')
r0=arr('run_plan')+arr('run_disturbance');d0=arr('dwell_plan')+arr('dwell_disturbance')
rate=arr('arrival_rates');beta=arr('alighting_rates')
dep0=origin[None,:]+np.cumsum(d0,axis=0)+np.vstack((np.zeros(J),np.cumsum(r0,axis=0)))
h0=np.diff(dep0,axis=1,prepend=prev[:,None])
weights=rate.copy();weights[:,1:]+=2.
target=np.full_like(rate,600);target[:,0]=0
cut=np.full_like(rate,270);cut[:,0]=0
lo=np.vstack((np.full_like(r0,-30),np.maximum(-15,20-d0)));hi=np.vstack((np.full_like(r0,30),np.full_like(d0,15)))
lo[4]=np.maximum(lo[4],300-r0[4]);hi[4]=np.minimum(hi[4],600-r0[4])
G=sp.kron(sp.csc_matrix(np.hstack((np.tril(np.ones((10,9)),-1),np.tril(np.ones((10,10)))))),sp.eye(J),format='csc')
D=sp.kron(sp.eye(S),sp.diags([np.ones(J),-np.ones(J-1)],[0,-1]),format='csc')
A=D@G
H=(sp.eye(V)+1.6*(G.T@G)+A.T@sp.diags(weights.ravel())@A).tocsc()
cost=G.T@(1.6*(dep0-plan).ravel())+A.T@(weights*h0-target).ravel()
con=sp.vstack([-A,sp.eye(V),-sp.eye(V)],format='csc')
rhs=np.r_[(h0-cut).ravel()-2e-7,hi.ravel()-1e-8,-lo.ravel()-1e-8]
settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1;settings.max_iter=150;settings.time_limit=100
settings.tol_gap_abs=1e-7;settings.tol_gap_rel=1e-10
res=clarabel.DefaultSolver(sp.triu(H).tocsc(),cost,con,rhs,[clarabel.NonnegativeConeT(len(rhs))],settings).solve()
print(res.status,flush=True)
u=np.array(res.x);mul=np.maximum(np.array(res.z[:N]),0.).reshape(S,J)
def calc(u):
 y=u.reshape(19,J);x=y[:9];g=y[9:]
 run=r0+x;dwell=d0+g
 dep=dep0+(G@u).reshape(S,J);a=dep-dwell
 h=np.diff(dep,axis=1,prepend=prev[:,None])
 return x,g,run,dwell,dep,a,h
def f12(dep,h,u):
 return .8*np.sum((dep-plan)**2)+np.sum((h[:,1:]-300)**2)+.5*np.sum(rate*h*h)+.5*(u@u)
x,g,run,dwell,d,a,h=calc(u)
assert (h>=cut-1e-7).all()
# Valid for any nonnegative headway multiplier and any center point. Minimize the tangent on original boxes.
grad=u+G.T@(1.6*(d-plan).ravel())+A.T@(weights*h-target-mul).ravel()
minimum=np.where(grad>=0,lo.ravel(),hi.ravel())
lower_service=f12(d,h,u)+np.sum(mul*(cut-h))+grad@(minimum-u)
def zeros():return np.zeros((S,J))
minimum_n=zeros();tra_lower=0.;aux_lower=0.
for i,tbl in enumerate(I['running_levels']):
 minimum_n[i]=np.minimum(1200,(1-beta[i])*minimum_n[i-1]+rate[i]*cut[i])
 margin=np.array(tbl['traction_kwh_per_tonne'])-.81*np.array(tbl['braking_kwh_per_tonne'])
 assert min(margin)>=0
 tra_lower+=min(margin)*np.sum(200+.075*minimum_n[i])
 aux_lower+=np.sum((50+.11*minimum_n[i])*(r0[i]+lo[i]+d0[i]+lo[9+i])/3600)
lower_energy=10*(tra_lower-.9*S*250+aux_lower)
lb=lower_service+lower_energy-1.
n,q,b,p,m=[zeros() for _ in range(5)]
for j in range(J):
 for i in range(S):
  last=n[i-1,j] if i else 0
  q[i,j]=beta[i,j]*last;p[i,j]=rate[i,j]*h[i,j]+(m[i,j-1] if j else 0)
  b[i,j]=min(p[i,j],1200-last+q[i,j]);n[i,j]=last+b[i,j]-q[i,j];m[i,j]=p[i,j]-b[i,j]
assert np.min(dwell-3-.03*(b+q))>=-1e-6
lev=np.zeros((9,J),int);tra,brk,acc,dec=[zeros() for _ in range(4)]
for i,t in enumerate(I['running_levels']):
 l=np.searchsorted(t['lower_time'],run[i],side='right')-1
 assert min(l)>=0
 lev[i]=l;mass=200+.075*n[i]
 tra[i]=mass*np.array(t['traction_kwh_per_tonne'])[l]
 brk[i+1]=mass*np.array(t['braking_kwh_per_tonne'])[l]
 acc[i]=np.array(t['acceleration_seconds'])[l];dec[i+1]=np.array(t['deceleration_seconds'])[l]
z=[];out=zeros();inc=zeros();candidates=0
for i in range(S):
 t=9-i
 O=np.maximum(0,np.minimum(a[i,:,None],(d[t]+acc[t])[None,:])-np.maximum((a[i]-dec[i])[:,None],d[t,None,:]))
 for j,k in zip(*np.nonzero(O>0)):
  candidates+=1;v=float(min(.7*brk[i,j]-out[i,j],tra[t,k]-inc[t,k],500/3600*O[j,k]))
  if v>1e-10:
   z.append([i,int(j),t,int(k),float(O[j,k]),v]);out[i,j]+=v;inc[t,k]+=v
saved,taken,begin,charged,after=[zeros() for _ in range(5)]
for j in range(J):
 begin[:,j]=250 if j==0 else after[:,j-1]
 saved[:,j]=np.minimum(.9*np.maximum(0,brk[:,j]-out[:,j]/.7),500-begin[:,j])
 charged[:,j]=begin[:,j]+saved[:,j]
 taken[:,j]=np.minimum(.9*charged[:,j],np.maximum(0,tra[:,j]-inc[:,j]))
 after[:,j]=charged[:,j]-taken[:,j]/.9
aux=zeros();aux[1:]=(50+.11*n[:-1])*(a[1:]-a[:-1])/3600
comp=dict(F1_timetable=.8*np.sum((d-plan)**2)+np.sum((h[:,1:]-300)**2),F2_waiting=np.sum(.5*rate*h*h)+1.5*np.sum(m[:,:-1]*h[:,1:]),F3_energy=10*np.sum(tra+aux-inc-taken),F4_control=.5*(u@u))
value=sum(comp.values())
v=dict(arrival=a,departure=d,dwell=dwell,run=run,dwell_adjustment=g,run_adjustment=x,headway=h,onboard=n,boarding=b,alighting=q,waiting_before=p,left_behind=m,traction=tra,braking=brk,levels=lev,immediate_out=out,immediate_in=inc,storage_saved=saved,storage_taken=taken,storage_before=begin,storage_after_charge=charged,storage_after_discharge=after,auxiliary=aux)
y={k:q.tolist() for k,q in v.items()};y.update(brake_traction_overlaps=z,objective_components=comp,objective_value=value,overlap_order='lexicographic')
save('solution.json',dict(problem_id='P0360',instance_sha256=sha(INPUT),decisions=y))
check=runpy.run_path(str(PROJECT/'feasibility_checker/empirical.py'))['check']('P0360',INPUT,P('solution.json'),P('.'))
assert check['passed'],check
assert abs(check['value']-value)<.00001
save('dual.json',dict(headway_multipliers=mul.tolist()))
audit=dict(model=sha(PROJECT/'mathematical_model.tex'),input=sha(INPUT),solution=sha(P('solution.json')),dual=sha(P('dual.json')),service_tangent=lower_service,energy_bound=lower_energy,lower_bound=lb,upper_bound=value+.001,gap_percent=100*(value+.001-lb)/lb,objective=value,components=comp,checker=check,trains=J,locations=S,native_overlap_slots=10*J**2,positive_time_pairs=candidates,used_immediate_pairs=len(z),peak_load=float(n.max()),left_behind=float(m.max()),min_headway=float(h[:,1:].min()),positive_immediate_kWh=float(out.sum()),storage_delivered_kWh=float(taken.sum()),scope='Volume-calibrated continuous corridor stress test. Retained normalized temporal shares, alighting and technical coefficients are not station-specific telemetry.')
save('certificate.json',audit)
print(audit)
