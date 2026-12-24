from solve_network import *
def solve():
 m=model();T=x['T'];K=range(T);L=x['L'];l=x['ell'];P=m.addVars(T);U=m.addVars(T,vtype='B');B=m.addVars(T,vtype='B');C=m.addVars(T)
 su=f(x['startup_USD']);sd=f(x['shutdown_USD']);dt=f(x['period_length']);lo=f(x['minimum_MW']);hi=f(x['maximum_MW']);V=f(x['V_MW']);W=f(x['Vbar_MW'])
 for t in K:
  U[t].Start=B[t].Start=P[t].Start=C[t].Start=0
  p=P[t-1] if t else f(x['x0']);b=B[t-1] if t else x['y0']
  m.addConstr(q(U[j]for j in range(max(t+1-L,0),t+1))<=B[t])
  m.addConstr(q(U[j]for j in range(max(t+1-l,0),t+1))<=1-(B[t-l] if t>=l else x['y0']))
  m.addConstr(B[t]-b<=U[t])
  m.addConstr(P[t]>=lo*B[t]);m.addConstr(P[t]<=hi*B[t])
  m.addConstr(P[t]-p<=W+(V-W)*b);m.addConstr(p-P[t]<=W+(V-W)*B[t])
  curve=x['f_t'][t];grid=list(map(f,curve['breakpoints_MW']));val=list(map(f,curve['values']));last=-1e100
  for j in range(2,len(grid)):
   a=(val[j]-val[j-1])/(grid[j]-grid[j-1]);assert a>=last;last=a
   m.addConstr(C[t]>=dt*(a*P[t]+(val[j]-a*grid[j])*B[t]))
 m.addConstr(P.sum()<=f(x['Q_MWh']))
 m.setObjective(q(C[t]+f(x['c_running_USD'][t])*B[t]+su*U[t]+sd*((B[t-1]if t else x['y0'])-B[t]+U[t])-f(x['xi_USD_per_MWh'][t])*P[t]for t in K))
 def extract(g):
  y=[round(g(B[t])) for t in K];u=[round(g(U[t]))for t in K]
  return dict(generation_MW=[g(P[t])for t in K],y=y,u=u,shutdown=[(y[t-1]if t else x['y0'])+u[t]-y[t]for t in K])
 run(m,extract,'Unit commitment MILP with exact convex perspective costs, USD')

