from solve_network import *
def solve():
 m=model();H=x['H'];K=range(H);U=x['units'];J=range(len(U));B=x['buses'];L=x['lines']
 status=m.addVars(H,len(U),vtype='B');up=m.addVars(H,len(U));down=m.addVars(H,len(U))
 p=m.addVars(H,len(U));w=m.addVars(H,len(U),4);w_used=m.addVars(H,ub=x['available_wind_kW'])
 sto=x['battery'];low,initial,high=sto['energy_kWh'];eta=f(sto['eta']);dt=f(x['delta_hour'])
 soc=m.addVars(H,lb=low,ub=high);charge=m.addVars(H,ub=sto['kW']);discharge=m.addVars(H,ub=sto['kW'])
 th=m.addVars(H,B,lb=-G.INFINITY);shed=m.addVars(H,B,obj=x['penalties'][0]);dump=m.addVars(H,B,obj=x['penalties'][1]);flow=m.addVars(H,len(L),lb=-G.INFINITY)
 for t in K:
  for j,u in enumerate(U):
   y=status[t,j];y.Start=u['init'];prior=status[t-1,j]if t else u['init'];prev=p[t-1,j]if t else u['p0']
   m.addConstr(y-prior==up[t,j]-down[t,j])
   m.addConstr(q(up[r,j]for r in range(max(0,t+1-u['ut']),t+1))<=y)
   m.addConstr(q(down[r,j]for r in range(max(0,t+1-u['dt']),t+1))<=1-y)
   m.addConstr(q(w[t,j,h]for h in range(4))==y)
   m.addConstr(p[t,j]==q(w[t,j,h]*v[0]for h,v in enumerate(u['vertices'])))
   for h,v in enumerate(u['vertices']):w[t,j,h].Obj=v[1]
   m.addConstr(p[t,j]-prev<=u['ramp']*prior+u['start']*(1-prior))
   m.addConstr(prev-p[t,j]<=u['ramp']*y+u['stop']*(1-y))
   if t:
    m.addConstr(p[t,j]<=u['rating']*y-(u['rating']-u['start'])*up[t,j])
    m.addConstr(prev<=u['rating']*prior-(u['rating']-u['stop'])*down[t,j])
  m.addConstr(soc[t]==(soc[t-1]if t else initial)+dt*(eta*charge[t]-discharge[t]/eta))
  m.addConstr(th[t,x['angle_reference']]==0)
  for k,line in enumerate(L):
   flow[t,k].LB=-line['cap'];flow[t,k].UB=line['cap']
   m.addConstr(flow[t,k]==line['B']*(th[t,line['end']]-th[t,line['start']]))
  for b in B:
   demand=x['demand_by_bus_kW'][t][b];shed[t,b].UB=demand
   prod=q(p[t,j]for j,u in enumerate(U)if u['bus']==b);m.addConstr(dump[t,b]<=prod)
   m.addConstr(prod-dump[t,b]+shed[t,b]+(w_used[t]if b==x['wind_bus']else 0)+(discharge[t]-charge[t]if b==sto['bus']else 0)+q((int(b==e['end'])-int(b==e['start']))*flow[t,l]for l,e in enumerate(L))==demand)
 def extract(g):
  return dict(units=[[dict(x=round(g(status[t,j])),u=g(up[t,j]),v=g(down[t,j]),p=g(p[t,j]),w=[g(w[t,j,k])for k in range(4)])for j in J]for t in K],
  wind_used=[g(w_used[t])for t in K],wind_spilled=[x['available_wind_kW'][t]-g(w_used[t])for t in K],
  charge=[g(charge[t])for t in K],discharge=[g(discharge[t])for t in K],storage=[g(soc[t])for t in K],
  angles=[[g(th[t,b])for b in B]for t in K],flows=[[g(flow[t,k])for k in range(len(L))]for t in K],load_shed=[[g(shed[t,b])for b in B]for t in K],generation_spilled=[[g(dump[t,b])for b in B]for t in K])
 run(m,extract,'DC network security dispatch MILP, 4 buses and 288 periods',scale=dt,safety=0)

