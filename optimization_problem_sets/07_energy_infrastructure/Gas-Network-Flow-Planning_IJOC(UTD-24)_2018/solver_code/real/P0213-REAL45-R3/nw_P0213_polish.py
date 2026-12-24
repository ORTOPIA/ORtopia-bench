"""Sequential convex update of all individual district ring exchanges."""
from solve_network import *
import numpy as np
def refine(base,emit,ep,core,FLO,local,meters,D,pipe,wt,N,P,J,c,src,sink,L):
 # Work in dimensionless branch and ring variables. Retain the original
 # nonlinear equalities in the final replay; trial QPs are not bounds.
 h=L[src];old=base[1];net=np.array([old['flow'][k] if k in FLO else sum(old['flow'][v] for v in meters[k]) for k in core])
 br={k:np.array([old['pipes']['branch_'+v] for v in meters[k]])/D[k] for k in local}
 rr={k:np.array([old['pipes']['ring_'+v] for v in meters[k]])/np.mean(D[k]) for k in local}
 m=model();m.Params.OutputFlag=0;m.Params.Method=2;m.Params.Crossover=0;m.Params.BarConvTol=1e-11
 qnet=[];obj=gp.QuadExpr()
 for k in FLO:
  v=m.addVar(lb=f(N[k]['lo']),ub=f(N[k]['hi']));qnet.append(v);obj+=wt[k]*(v-f(N[k]['ref']))*(v-f(N[k]['ref']))
 R={};T={};constraints={};dr=[];dt=[]
 for k in local:
  M=meters[k];d=D[k];mu=np.mean(d);idx=range(len(M))
  t=T[k]=[m.addVar(lb=.2,ub=f(pipe['branch_'+v]['hi'])/d[i]-2e-9) for i,v in enumerate(M)]
  r=R[k]=[m.addVar(lb=f(pipe['ring_'+v]['lo'])/mu+2e-9,ub=f(pipe['ring_'+v]['hi'])/mu-2e-9) for v in M]
  qnet.append(-q(w*v for w,v in zip(d,t)))
  for i,v in enumerate(M):
   a=N[v];l=m.addVar(lb=f(a['lo'])/d[i]+2e-9,ub=f(a['hi'])/d[i]-2e-9);ref=f(a['ref'])
   m.addConstr(l==-t[i]+(mu/d[i])*(r[i]-r[i-1]));obj+=wt[v]*(d[i]*l-ref)*(d[i]*l-ref)
   j=(i+1)%len(M);constraints[k,i]=m.addConstr(t[j]-t[i]-.01*r[i]==0)
 m.addConstr(q(qnet)==0)
 m.update()
 for it in range(90):
  if left()<100:break
  reg=1e-3 if it<8 else .02 if it<20 else .15 if it<34 else 1 if it<50 else 20 if it<68 else 2e4
  term=obj.copy();flow=J@net
  for i,v in enumerate(P[sink]):
   if not v:continue
   fq=q(qnet[a]*u for a,u in enumerate(J[i]) if u);w=v*c[i];a=flow[i]
   term+=2*w*abs(a)*fq
   if w*a>=0:term+=abs(w)*(fq-a)*(fq-a)
  for k in local:
   for i,(r,t) in enumerate(zip(R[k],T[k])):
    j=(i+1)%len(R[k]);z=rr[k][i];a=br[k][i];b=br[k][j]
    row=constraints[k,i];row.RHS=b*b-a*a-.5*z*abs(z)
    m.chgCoeff(row,T[k][j],2*b);m.chgCoeff(row,t,-2*a);m.chgCoeff(row,r,-abs(z))
    term+=reg*((r-z)*(r-z)+(t-a)*(t-a))
  m.setObjective(term);m.Params.TimeLimit=max(.2,min(left()-30,20));m.optimize()
  if not m.SolCount:print('polish stopped',m.Status);break
  b={k:np.array([v.X for v in T[k]]) for k in local}
  a={k:np.array([v.X for v in R[k]]) for k in local}
  diff=max(max(abs(a[k]-rr[k])) for k in local)
  net=np.array([v.X if i<len(FLO) else v.getValue() for i,v in enumerate(qnet)])
  rr,br=a,b
  err=max(np.max(abs(np.roll(b[k]**2,-1)-b[k]**2-.5*a[k]*abs(a[k]))) for k in local)
  print('iter',it,'step',diff,'resid',err,flush=True)
  if err<3e-9 and abs(sum(net))<1e-8:
   emit(net,h,br,{k:rr[k]*np.mean(D[k]) for k in local},0.)
  if diff<5e-6 and err<1e-10:break
 m.dispose()

