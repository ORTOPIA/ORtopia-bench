from solve_network import *
import numpy as np
from nw_P0360_state import evaluate
from nw_P0360_replay import check_solution
def solve():
 S=range(10);R=range(9);J=range(x['operating_trains'])
 rp=np.asarray(x['run_plan'],float);dp=np.asarray(x['dwell_plan'],float)
 wr=np.array(x['run_disturbance'],float);wg=np.array(x['dwell_disturbance'],float)
 plan=np.asarray(x['departure_plan'],float);rate=np.asarray(x['arrival_rates'])
 levels=x['running_levels'];active=[bool(i<9 and max(levels[i]['traction_kwh_per_tonne'])) for i in S]
 lb=[0.];best=[1e100,None,None]
 def emit():
  v,y,c=best;save('min',v,y,lb[0],False,'Continuous timetable with level-wise convex envelopes, exact passenger/storage replay and energy dispatch LP',c)
 def validate(z):
  v=sum(z['objective_components'].values());z['objective_value']=v;z['overlap_order']='braking station, braking train, traction station, traction train, seconds, kWh, all indices zero-based, omitted exchanges zero'
  ok=check_solution(x,z);assert ok['passed'],ok
  if v<best[0]:best[:]=v,z,ok;emit()
 def energy(z):
  tra=np.array(z['traction']);brk=np.array(z['braking'])
  m=model();m.Params.OutputFlag=0;m.Params.TimeLimit=max(.1,min(100,left()-12))
  zvar={};O=defaultdict(list);I=defaultdict(list)
  for s,j,t,k,h,v in z['brake_traction_overlaps']:
   a=m.addVar(ub=h*500/3600);zvar[s,j,t,k]=a;O[s,j].append(a);I[t,k].append(a)
  dis=m.addVars(S,J);charged=m.addVars(S,J,ub=500)
  for s in S:
   state=250
   for j in J:
    o=q(O[s,j]);fwd=q(I[s,j])
    m.addConstr(o<=.7*brk[s,j]);m.addConstr(dis[s,j]+fwd<=tra[s,j])
    m.addConstr(charged[s,j]<=state+.9*(brk[s,j]-o/.7))
    m.addConstr(dis[s,j]<=.9*charged[s,j])
    state=charged[s,j]-dis[s,j]/.9
  m.setObjective(dis.sum()+q(zvar.values()),G.MAXIMIZE);m.optimize()
  if not m.SolCount:m.dispose();return
  # Actual min/max storage update is replayed independently of the LP.
  out,imp,sv,tk,st,ch,af=(np.zeros_like(tra) for _ in range(7))
  over=[]
  for s,j,t,k,h,_ in z['brake_traction_overlaps']:
   v=max(0,min(.7*brk[s,j]-out[s,j],tra[t,k]-imp[t,k],h*500/3600,zvar[s,j,t,k].X))
   out[s,j]+=v;imp[t,k]+=v;over.append([s,j,t,k,h,v])
  m.dispose()
  for s in S:
   a=250.
   for j in J:
    st[s,j]=a;sv[s,j]=min(500-a,.9*max(0,brk[s,j]-out[s,j]/.7));ch[s,j]=a+sv[s,j]
    tk[s,j]=min(.9*ch[s,j],max(0,tra[s,j]-imp[s,j]));a=max(0.,ch[s,j]-tk[s,j]/.9);af[s,j]=a
  v=10*np.sum(tra+np.array(z['auxiliary'])-imp-tk)
  z=dict(z,immediate_out=out.tolist(),immediate_in=imp.tolist(),storage_before=st.tolist(),storage_saved=sv.tolist(),storage_after_charge=ch.tolist(),storage_taken=tk.tolist(),storage_after_discharge=af.tolist(),brake_traction_overlaps=over,objective_components=dict(z['objective_components'],F3_energy=float(v)))
  z['validation']={'grid_energy_kwh':v/10,'dispatch_method':'replay LP exchanges'}
  validate(z)
 def consider(X,G0):
  X=np.clip(X,-30,30);X[4]=np.clip(X[4],300-rp[4]-wr[4],600-rp[4]-wr[4]);G0=np.clip(G0,-15,15)
  for factor in [1,.999999,.99,.9,.75,.5,0]:
   v,z=evaluate(x,X*factor-(1-factor)*wr,G0*factor-(1-factor)*wg,True)
   if z is None:continue
   print('interpolation',factor,'score',v,flush=True);validate(z);energy(z);break
 consider(-wr,-wg)
 # Cost lower envelope for a segment. Each store can discharge at most
 # .9*250 + .81*braking - .81/.7*immediate exports in total. A station
 # with no traction can export at most .7 of its braking energy.
 m=model();m.Params.Method=2;m.Params.Crossover=0;m.Params.BarConvTol=1e-10
 u=m.addVars(S,J,lb=-G.INFINITY);h=m.addVars(S,J,lb=0)
 g=m.addVars(S,J,lb=-15,ub=15);r=m.addVars(R,J,lb=-30,ub=30);y=m.addVars(R,J)
 parts={};obj=gp.QuadExpr();obj.addConstant(-2250*sum(active))
 for j in J:
  prevn=0.
  for s in S:
   g[s,j].LB=max(-15,20-dp[s,j]-wg[s,j])
   m.addConstr(u[s,j]==g[s,j]+wg[s,j]+(u[s-1,j]+r[s-1,j]+wr[s-1,j] if s else 0))
   m.addConstr(h[s,j]==u[s,j]+plan[s,j]-(u[s,j-1]+plan[s,j-1] if j else x['previous_departures'][s]))
   if j:h[s,j].LB=270;obj+=(h[s,j]-300)*(h[s,j]-300)
   obj+=.8*u[s,j]*u[s,j]+.5*g[s,j]*g[s,j]+.5*rate[s,j]*h[s,j]*h[s,j]
   if s==9:continue
   n=min(1200,(1-x['alighting_rates'][s][j])*prevn+rate[s,j]*(270 if j else 0));prevn=n
   base=rp[s,j]+wr[s,j];l=max(-30,300-base) if s==4 else -30;v=min(30,600-base) if s==4 else 30
   r[s,j].LB=l;r[s,j].UB=v
   obj+=(50+.11*n)/360*(dp[s,j]+wg[s,j]+g[s,j]+base+r[s,j])+y[s,j]
   T=levels[s];intervals=[]
   for k,t in enumerate(T['lower_time']):
    lo=max(l,t-base);hi=min(v,T['lower_time'][k+1]-base if k+1<len(T['lower_time']) else v)
    if hi<lo:continue
    coeff=T['traction_kwh_per_tonne'][k]-(.81 if active[s+1] else .7)*T['braking_kwh_per_tonne'][k]
    assert coeff>=0
    intervals.append((lo,hi,10*(200+.075*n)*coeff))
   parts[s,j]=intervals
 m.setObjective(obj)
 def tangent(key,alpha):
  def dev(a,b,c):
   t=max(a,min(alpha,b));return .5*t*t+c-alpha*t
  intercept=min(dev(*t) for t in parts[key])
  m.addConstr(y[key]>=alpha*r[key]+intercept)
 for key in parts:
  for a in range(-30,31,6):tangent(key,a)
 def arr(V,rows):return np.array([[V[i,j].X for j in J]for i in rows])
 for it in range(5):
  if left()<50:return
  m.Params.TimeLimit=min(400,max(.1,left()-30));m.optimize()
  if m.Status!=G.OPTIMAL:break
  lb[0]=max(lb[0],min(m.ObjVal,m.ObjBound)-.1)
  emit()
  X=arr(r,R);G0=arr(g,S);consider(X,G0)
  if it<4:
   for key,row in parts.items():
    v=X[key]
    tangent(key,v)
    for (lo,h0,a),(l1,hi,b) in zip(row,row[1:]):
     if a>b:
      # Tangent whose chord bridges the jump to the next interval.
      alpha=l1-math.sqrt(2*(a-b))
      if alpha-2<v<l1+1:tangent(key,alpha)
 if not m.SolCount:return
 # Resolve the smooth timetable QP for several candidate level selections.
 m.reset()
 for key in parts:
  t=r[key];obj+=.5*t*t-y[key]
 m.setObjective(obj)
 for vfac in [.5,.85,.15,.99,.01]:
  if left()<30:break
  for key,row in parts.items():
   v=X[key];sel=0
   for k,(_,h0,a) in enumerate(row[:-1]):
    b=row[k+1][2]
    if v>=h0-vfac*math.sqrt(max(0,2*(a-b))):sel=k+1
   low,high,_=row[sel];t=r[key];t.LB=low;t.UB=high
  m.Params.TimeLimit=min(300,max(.1,left()-20));m.optimize()
  if m.Status==G.OPTIMAL:consider(arr(r,R),arr(g,S))

