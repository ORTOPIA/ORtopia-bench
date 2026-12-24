from util import *
import gurobipy as gp
from scipy import sparse
import v2g35 as mod
pid='P0035';d,a=load(pid)
n=len(a['draw']);ep=d['eta_charge'];em=d['eta_discharge'];dt=d['dt']
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
D=sparse.eye(n)-sparse.diags(np.ones(n-1),-1)
def run(lower):
 m=gp.Model(env=env);m.Params.Method=1;m.Params.Threads=1
 x=m.addMVar(n,lb=-a['discharge'],ub=a['charge'],obj=a['buy'])
 r=m.addMVar(n,ub=np.full(n,25.),obj=-a['premium']);u=m.addMVar(n,ub=np.full(n,100.));q=m.addMVar(n,lb=-300.,ub=300.)
 z=m.addMVar(1,obj=1.,ub=500.)
 m.addConstr(r+x<=a['charge']);m.addConstr(r-x<=a['discharge'])
 m.addConstr(u>=ep*r);m.addConstr(u>=r/em-(1/em-ep)*x)
 m.addConstr(D@q==dt*(ep*x-a['draw']))
 extvars={}
 for side,sign,h in (('upper',1,ep*r),('lower',-1,u)):
  lim=(d['upper']-d['initial_hi'])if sign==1 else(d['initial_lo']-d['lower'])
  for end in [False,True]:
   tag='terminal' if end else 'state'
   w=d[tag+'_window'];g=d[tag+'_budget_steps']
   # share covers over all prefixes, fold future covering budget charges onto last prefix element.
   if lower and not end:
    cum=m.addMVar(n,ub=1e5);m.addConstr(D@cum==(g/w)*h)
    m.addConstr(sign*q+dt*cum<=lim)
   else:
    nm=('end_' if end else '')+side
    aa=extvars[nm+'_lambda']=m.addMVar(n,ub=100)
    bb=extvars[nm+'_theta']=m.addMVar(n,ub=100)
    M=sum(sparse.diags(np.ones(n-j),j,shape=(n,n)) for j in range(w))
    m.addConstr(aa+M@bb>=h)
    if end:
     wt=d['terminal_over'if sign==1 else 'terminal_under']
     start=d['initial_hi'if sign==1 else 'initial_lo']
     m.addConstr(wt*(sign*(q[-1]+start-d['terminal_target'])+dt*(aa.sum()+g*bb.sum()))<=z[0])
    else:
     al=m.addMVar(n,ub=1e6);bl=m.addMVar(n,ub=1e6)
     m.addConstr(D@al==aa);m.addConstr(D@bl==bb)
     y=np.minimum(np.arange(n)+w-1,n-1)
     m.addConstr(sign*q+dt*(al+g*bl[y])<=lim-.000001)
 m.optimize()
 print('phase',lower,m.Status,m.ObjVal,flush=True);assert m.Status==2
 if lower:
  M=m.getA();c=m.Obj;lb=m.LB;ub=m.UB
  y=np.array(m.Pi);rhs=m.RHS;sense=np.asarray(m.Sense)
  y[sense=='<']=np.minimum(0,y[sense=='<']);y[sense=='>']=np.maximum(0,y[sense=='>'])
  r=c-M.T@y;bd=y@rhs+np.minimum(r*lb,r*ub).sum()
  np.save('dual35.npy',y);return float(bd-.000001)
 s=dict(base=x.X,reserve=r.X,envelope=u.X,net=q.X,penalty=z.X)
 for key,var in extvars.items():
  y=var.X
  if key.startswith('end'):s[key]=y;continue
  out=[]
  for j in range(n):
   f=y[:j+1].copy()
   if key.endswith('theta'):f[-1]=y[j:j+d['state_window']].sum()
   out.append(f)
  s[key]=np.concatenate(out)
 return s,m.ObjVal
lb=run(True);sol,ub=run(False)
save(pid,d,a,sol,dict(lower=lb,upper=ub+1.e-5,exact=False,method='LP lower dual with feasible uniform fractional activations in every prefix, exact terminal support. Feasible upper by shared full-horizon dual covers folded into each prefix, original dimensions restored.'))

