from solve_network import *
import numpy as np
from scipy.optimize import minimize
def solve():
 N=x['nodes'];E=x['pipes'];stable=[k for k in N if '_meter_' not in k];FLO=[k for k in stable if 'role' in N[k]]
 pos={k:i for i,k in enumerate(stable)}
 pipe={e['id']:e for e in E};ep=[e for e in E if '_meter_' not in e['id']]
 local=sorted(set(k.split('_meter_')[0] for k in N if '_meter_' in k));core=FLO+local
 assert len(ep)==len(stable)-1 and set(x['source_head_cost'])=={'1'}
 H=np.zeros((len(stable),len(ep)));A=np.zeros((len(stable),len(core)))
 for j,e in enumerate(ep):H[pos[e['u']],j]=1;H[pos[e['v']],j]=-1
 for j,k in enumerate(core):A[pos[k],j]=1
 src=pos['node_1'];sink=pos['node_20']
 sub=np.arange(len(stable))!=src
 T=np.linalg.inv(H[sub]);P=np.zeros_like(H);P[sub]=T.T
 J=T@A[sub];c=np.array([f(e['c']) for e in ep])
 wt={k:f(x[{'entry':'entry_penalty','export':'export_penalty','local':'withdrawal_penalty'}[a['role']]]) for k,a in N.items() if 'role'in a}
 meters={u:[u+'_meter_'+str(i) for i in range(160)] for u in local}
 D={u:np.array([2/math.sqrt(f(pipe['branch_'+v]['c'])) for v in z]) for u,z in meters.items()}
 L=np.array([f(N[k]['pmin'])**2 for k in stable]);U=np.array([f(N[k]['pmax'])**2 for k in stable])
 lower=L[src]+L[sink];best=[math.inf,None,None]
 def evaluate(net,h,branches,rings,bd):
  flow={k:float(net[core.index(k)]) for k in FLO}
  ew=J@net;heads=h+P@(c*ew*abs(ew));h2=dict(zip(stable,heads.tolist()));pf={e['id']:float(a) for e,a in zip(ep,ew)}
  for u,Z in meters.items():
   for i,k in enumerate(Z):
    t=branches[u][i];r=rings[u][i];b=t*D[u][i]
    pf['branch_'+k]=b;pf['ring_'+k]=r;flow[k]=-b+r-rings[u][i-1];h2[k]=h2[u]-4*t*t
  bal=defaultdict(float);err=0
  for e in E:
   v=pf[e['id']];a=e['u'];b=e['v'];bal[a]+=v;bal[b]-=v
   err=max(err,f(e['lo'])-v,v-f(e['hi']),abs(h2[a]-h2[b]-f(e['c'])*v*abs(v)))
  for k,a in N.items():
   v=flow.get(k,0.);err=max(err,f(a.get('lo',0))-v,v-f(a.get('hi',0)),f(a['pmin'])**2-h2[k],h2[k]-f(a['pmax'])**2,abs(bal[k]-v))
  if err>2e-8:print('residual too high',err);return
  value=h2['node_1']+h2['node_20']+sum(wt[k]*(z-f(N[k]['ref']))**2 for k,z in flow.items())
  if value<best[0]:best[:]=value,dict(head2=h2,pipes=pf,flow=flow),float(err)
  emit(bd)
 def emit(bd):
  if best[1] is not None:save('min',best[0],best[1],bd,False,'Tree hydraulic reduction, cyclic meter transfer search and sequential QP; outer pressure/flow relaxation',dict(max_residual=best[2],all_pipes=len(E)))
 def trial(fac):
  # Relative district drops, induced by alternating ring exchanges.
  # The odd group is scaled so signed squares around each cycle sum to zero.
  delta={};rings={};bounds=[];init=[];Q=[];R=[];W=[]
  for k in FLO:
   bounds.append((f(N[k]['lo']),f(N[k]['hi'])));init.append(f(N[k]['ref']));Q.append(init[-1]);W.append(wt[k])
  for u,Z in meters.items():
   d=D[u];cap=np.array([f(pipe['ring_'+k]['hi']) for k in Z])
   ring=cap*fac;ring[1::2]*=-np.linalg.norm(cap[::2])/np.linalg.norm(cap[1::2])
   rings[u]=ring
   slope=np.array([f(pipe['ring_'+k]['c']) for k in Z])*ring*abs(ring)/4
   assert abs(sum(slope))<1e-10
   dt=delta[u]=np.r_[0,np.cumsum(slope[:-1])]
   gain=ring-np.roll(ring,1)
   lo=np.array([(-f(N[k]['hi'])+z)/b for k,z,b in zip(Z,gain,d)])
   hi=np.array([min(-f(N[k]['lo'])+z,f(pipe['branch_'+k]['hi']))/b for k,z,b in zip(Z,gain,d)])
   bounds.append((max(lo*lo-dt),min(hi*hi-dt)));init.append(1.)
   R.append(np.array([f(N[k]['ref']) for k in Z])-gain)
  bounds.append((L[src],U[src]));init.append(L[src]);n=len(FLO);m=len(core)
  Q=np.asarray(Q);W=np.asarray(W)
  def arr(v):
   net=v[:-1].copy();obj=np.sum(W*(v[:n]-Q)**2);grad=np.zeros(m+1);grad[:n]=2*W*(v[:n]-Q);grad[-1]=1
   deriv=np.ones(m);br={}
   for i,u in enumerate(local):
    d=D[u];j=i+n;t=np.sqrt(v[j]+delta[u]);br[u]=t;a=-d*t-R[i];obj+=a@a;net[j]=-d@t;deriv[j]=-.5*d@(1/t);grad[j]=-a@(d/t)
   e=J@net;heads=v[-1]+P@(c*e*abs(e))
   dh=np.column_stack((P@((2*c*abs(e))[:,None]*J)*deriv,np.ones(len(heads))))
   jac=np.r_[deriv,0]
   hs=[];dj=[]
   for i,u in enumerate(local):
    g=dh[pos[u]].copy();g[n+i]-=4
    hs.extend([heads[pos[u]]-4*(v[n+i]+max(delta[u]))-1225,3025-heads[pos[u]]+4*(v[n+i]+min(delta[u]))]);dj.extend([g,-g])
   ine=np.r_[heads[sub]-L[sub],U[sub]-heads[sub],hs,420-e,420+e]
   de=np.column_stack([J*deriv,np.zeros(len(e))])
   dg=np.vstack((dh[sub],-dh[sub],dj,-de,de))
   return obj+v[-1]+heads[sink],grad+dh[sink],sum(net),jac,ine,dg,net,br
  cache=[None,None]
  def fx(v,t):
   if not np.array_equal(v,cache[0]):cache[:]=v.copy(),arr(v)
   return cache[1][t]
  sol=minimize(lambda v:fx(v,0),np.array(init),method='SLSQP',bounds=bounds,jac=lambda v:fx(v,1),constraints=[dict(type='eq',fun=lambda v:fx(v,2),jac=lambda v:fx(v,3)),dict(type='ineq',fun=lambda v:fx(v,4),jac=lambda v:fx(v,5))],options={'ftol':1e-10,'maxiter':400})
  print(fac,sol.message,sol.fun,flush=True)
  evaluate(fx(sol.x,6),sol.x[-1],fx(sol.x,7),rings,lower)
 for frac in [0,1,.75,.9,.98,.5,.25]:trial(frac)
 if best[1] and left()>150:
  from nw_P0213_polish import refine
  refine(best,evaluate,ep,core,FLO,local,meters,D,pipe,wt,N,P,J,c,src,sink,L)
 # Global lower bound. Retain the trunk hydraulics between both entries,
 # exact flow balances, and necessary neighboring branch pressure limits.
 m=model();m.Params.NonConvex=2;m.Params.TimeLimit=max(.2,left()-16)
 V={k:m.addVar(lb=f(N[k]['lo']),ub=f(N[k]['hi'])) for k in wt}
 root={k:V[k] for k in FLO}
 for u,Z in meters.items():
  d=D[u];rc=np.array([f(pipe['ring_'+k]['hi']) for k in Z]);r=[m.addVar(lb=-t,ub=t) for t in rc]
  lo=np.array([(-f(N[k]['hi'])-rc[i-1]-rc[i])/d[i] for i,k in enumerate(Z)]);assert min(lo)>0
  t=[m.addVar(lb=lo[i],ub=f(pipe['branch_'+k]['hi'])/d[i]) for i,k in enumerate(Z)]
  for i,k in enumerate(Z):
   j=(i+1)%len(Z);m.addConstr(V[k]==-d[i]*t[i]+r[i]-r[i-1])
   dt=f(pipe['ring_'+k]['c'])*rc[i]**2/4/(lo[i]+lo[j]);m.addConstr(t[j]-t[i]<=dt+1e-10);m.addConstr(t[i]-t[j]<=dt+1e-10)
   # If y = d*r*abs(r)/(t[i]+t[j]), then on normalized flow a in
   # [-1,1], y <= A*a^2 for a>=0 and y <= -B*a^2 otherwise.
   # A supporting line on the negative half extending above both
   # endpoints of the positive half is a globally valid upper bound.
   den=f(pipe['branch_'+k]['hi'])/d[i]+f(pipe['branch_'+Z[j]]['hi'])/d[j]
   B=f(pipe['ring_'+k]['c'])*rc[i]**2/4/den
   xi=math.sqrt(1+dt/B)-1
   v=2*B*xi/rc[i];offset=B*xi**2+1e-10
   m.addConstr(t[j]-t[i]-v*r[i]<=offset)
   m.addConstr(t[i]-t[j]+v*r[i]<=offset)
  root[u]=q(V[k] for k in Z)
 m.addConstr(q(root.values())==0)
 h1=m.addVar(lb=L[src],ub=U[src]);h2=m.addVar(lb=L[sink],ub=U[sink])
 shift=[]
 for i,a in enumerate(P[sink]):
  if not a:continue
  z=m.addVar(lb=-420,ub=420);m.addConstr(z==q(root[k]*J[i,j] for j,k in enumerate(core)))
  ab=m.addVar(ub=420);m.addGenConstrAbs(ab,z);shift.append(a*c[i]*ab*z)
 m.addConstr(h2==h1+q(shift))
 obj=h1+h2+q(wt[k]*(v-f(N[k]['ref']))*(v-f(N[k]['ref'])) for k,v in V.items())
 m.setObjective(obj);m.Params.MIPGap=1e-7
 last=[0.]
 def cb(m,w):
  if w==G.Callback.MIP and time.time()>last[0]+45:
   last[0]=time.time();b=m.cbGet(G.Callback.MIP_OBJBND)
   if lower<b<1e9:emit(b-1e-5)
 m.optimize(cb)
 if lower<m.ObjBound<1e9:emit(m.ObjBound-1e-5)


