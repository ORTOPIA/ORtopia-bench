from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0476-TriMet72-coupled-forecast-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0476-TriMet72-coupled-forecast-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0476'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def gap(a,b):
 need(a<=b,'lower exceeds upper')
 return float((b-a)/min(abs(a),abs(b))) if a*b>0 else (0 if a==b else None)


def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))


pid='P0476'

def regions(d):
 q=F(d['critical_flow']);rho=F(d['jam_density']);v=F(d['free_flow_speed']);light=F(d['light_position'])
 red=F(d['red']);cycle=F(d['cycle']);t0=F(d['start_cycle_time']);dt=F(d['step_seconds']);N=d['N']
 need(0<t0<red<t0+dt*N<cycle and dt==F(d['tau_seconds'])==2,'one frozen horizon')
 need(N==max(5,(d['observed_seconds_to_next_service']-d['observed_remainder_seconds'])/dt),'Eq24')
 samples=[F(x) for x,n in d['rate_counts'].items() for _ in range(n)]
 need(len(samples)==59 and 0<min(samples)<=max(samples)<q and rho>q/v,'inflow support')
 # RC in (30) uses strict x > queue boundary. Event mass >= alpha means x exceeds
 # at least ceil(alpha*n) of the n ordered boundaries; ties are treated exactly.
 a=F(d['probability_level'])*len(samples);j=(a.numerator+a.denominator-1)//a.denominator-1
 w2=w4=-q/(rho-q/v)
 R={}
 for i in range(1,N+1):
  t=t0+i*dt
  # residual wave assumed clear at red onset. W4 pressure line is weaker in (30).
  lows=sorted(light-t*r/(rho-r/v)for r in samples)
  lo=max(lows[j],light+w4*t);hi=min(light,light+w2*(t-red))
  if lo<hi:R[str(i)]=[str(lo),str(hi)]
  # (29), last inequality, literal next-cycle W4 boundary lies above the signal.
  need(light+w4*(t-cycle)>light,'Eq29')
 need(R==d['forbidden_m'],'empirical discretization and Eq30 disagree')
 return R

def evaluate(d,x):
 need(set(x)=={'v_des_m_s'} and len(x['v_des_m_s'])==d['N'],'one length-N vector')
 u=list(map(F,x['v_des_m_s']));N=len(u);dt=F(d['step_seconds']);R=regions(d);cap=F(d['control_cap']);v,y=map(F,d['initial_state'])
 need(v==y==0 and all(0<=w<=cap for w in u),'Eq34')
 L=F(d['length']);Q=F(d['tracking_weight']);W=F(d['control_weight']);need(min(Q,W)>0,'positive Q,R')
 val=0;error=[];tr=[];critical=F(d['free_flow_speed'])
 for i,w in enumerate(u,1):
  y,v=y+dt*v,w
  a=F(i,N);ref=L*a*a*(3-2*a);tr.append(y)
  if str(i) in R:
   lo,hi=map(F,R[str(i)]);need(not lo<y<hi or v==critical,'Eq38 critical speed')
  error.append(Q*(y-ref));val+=(Q*y*(y-2*ref)+W*w*w)/2
 need(abs(y-L)<F(d['terminal_tolerance_m']) and v==0,'Eq35/36')
 # Since x_1,...,x_i do not depend on u_i, the gradient starts at x_(i+1).
 # Dropping all constraints except the box is a global relaxation. The supporting
 # hyperplane of the positive-definite original quadratic is a rational lower bound.
 grad=[W*w+dt*sum(error[i+1:]) for i,w in enumerate(u)]
 lb=val+sum(min(-w*g,(cap-w)*g)for w,g in zip(u,grad))
 return dict(objective=float(val),exact=str(val),lower=float(lb),lower_exact=str(lb),gap=gap(lb,val),terminal_error=float(y-L),states_m=list(map(float,tr)),steps=N,rate_samples=sum(d['rate_counts'].values()))

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def solve(M,b):
 n=len(b);A=[list(map(F,r))+[F(y)] for r,y in zip(M,b)]
 for j in range(n):
  k=next(i for i in range(j,n) if A[i][j]);A[k],A[j]=A[j],A[k]
  A[j]=[v/A[j][j]for v in A[j]]
  for i in range(n):
   if i!=j and A[i][j]:A[i]=[v-A[i][j]*u for v,u in zip(A[i],A[j])]
 return [r[-1]for r in A]

def proof(d,regions,check):
 N=d['N'];r=regions(d);cap=F(d['control_cap'])
 need(F(d['free_flow_speed'])>cap,'region antecedent need not be false')
 Q=F(d['tracking_weight']);R=F(d['control_weight']);L=F(d['length']);dt=F(d['step_seconds'])
 need(Q>0 and R>0 and d['initial_state']==[0,0]and dt==F(d['tau_seconds']),'strictly convex')
 ref=[L*F(i,N)**2*(3-2*F(i,N))for i in range(1,N+1)]
 A=[[dt*int(i>j)for j in range(N)]for i in range(N)]
 tr=list(zip(*A));H=[[Q*dot(x,y)+R*(j==i)for j,y in enumerate(tr)]for i,x in enumerate(tr)]
 b=[Q*dot(a,ref)for a in tr];a=A[2];p=solve(H,b);h=solve(H,a)
 need(dot(a,h)>0 and all(dot(row,p)==z and dot(row,h)==v for row,z,v in zip(H,b,a)),'Q inverse')
 def cost(u):return sum(x*(dot(row,u)-2*y)for row,x,y in zip(H,u,b))/2
 out=[]
 for sign,v in zip([-1,1],map(F,r['3'])):
  # x3 is outside the open critical region because v_C > v_max.
  # Relax every other restriction. KKT grad = q*a points inward on the
  # feasible half-space. Thus the objective cannot decrease there.
  q=(v-dot(a,p))/dot(a,h);u=[y+q*x for y,x in zip(p,h)]
  need(q*sign>=0 and dot(a,u)==v and all(dot(row,u)-y==q*x for row,y,x in zip(H,b,a)),'branch KKT fails')
  out.append((cost(u),u,dict(side='left'if sign==-1 else'right',x3=v,gradient_factor=q,lower=cost(u))))
 value,u,_=min(out,key=lambda z:z[0]);x=dict(v_des_m_s=list(map(str,u)));replay=check(d,x)
 need(F(replay['exact'])==value,'exact branch bound vs full primal')
 return dict(status='exact_optimum',value=float(value),objective_exact=value,lower_exact=value,gap=0,branches=[r[2]for r in out],replay=replay,method='Single-vector Eq33. Critical speed exceeds the control cap and the time step equals tau, so x3 must avoid the open critical interval. Both half-space relaxations have exact rational KKT multipliers. The better minimizer passes all constraints including strict terminal tolerance.',decisions=x)



def check(d,x):
 replay=evaluate(d,x);cert=proof(d,regions,evaluate);lb=cert['lower_exact'];u=F(replay['exact'])
 return dict(**{k:v for k,v in replay.items()if k not in ('lower','lower_exact','gap')},lower=float(lb),lower_exact=lb,gap=gap(lb,u),optimal=lb==u,halfspace_proof=cert['branches'])
