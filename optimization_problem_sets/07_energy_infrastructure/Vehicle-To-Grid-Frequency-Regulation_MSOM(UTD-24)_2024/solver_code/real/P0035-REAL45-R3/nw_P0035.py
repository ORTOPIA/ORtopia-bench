from solve_network import *
def solve():
 m=model();n=x['K'];dt=f(x['hours_per_slot']);eta=f(x['efficiency_charge']);di=1/f(x['efficiency_discharge'])-eta
 z=m.addVar(obj=1);K=range(n);b=m.addVars(n);r=m.addVars(n);l=m.addVars(n);soc=m.addVars(n);hi=m.addVars(n);lo=m.addVars(n)
 h=x['rolling_window_slots'];a=f(x['terminal_penalty_EUR_per_kWh']);target=x['target_kWh']
 for i in K:
  cap=x['connected'][i]*f(x['rated_kW']);b[i].Obj=dt*f(x['power_price'][i]);r[i].Obj=-dt*f(x['forecast_reserve_price'][i])
  m.addConstr(b[i]+r[i]<=cap);m.addConstr(-b[i]+r[i]<=cap)
  m.addConstr(l[i]>=eta*r[i]);m.addConstr(l[i]>=(eta+di)*r[i]-di*b[i])
  m.addConstr(soc[i]==(soc[i-1] if i else x['initial_kWh'])+dt*(eta*b[i]-f(x['driver_kW'][i])))
  for u,vt in [(hi,eta*r[i]),(lo,l[i])]:
   if i:m.addConstr(u[i]>=u[i-1])
   m.addConstr(u[i]>=vt+(u[i-h]if i>=h else 0))
  m.addConstr(soc[i]+dt*hi[i]<=x['upper_kWh']);m.addConstr(soc[i]-dt*lo[i]>=x['lower_kWh'])
  m.addConstr(z>=a*(soc[n-1]+eta*dt*r[i]-target));m.addConstr(z>=a*(target-soc[n-1]+dt*l[i]))
 def extract(g):
  return {k:[g(w[i])for i in K] for k,w in [('baseline_kW',b),('reserve_kW',r),('net_kWh',soc),('loss',l),('rolling_up',hi),('rolling_down',lo)]}|{'terminal_penalty_EUR':g(z),'direction':'positive charging'}
 run(m,extract,'Full robust LP via rolling single-activation prefix recurrences, EUR')

