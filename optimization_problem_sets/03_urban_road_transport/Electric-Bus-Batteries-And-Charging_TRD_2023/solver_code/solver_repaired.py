"""Bus battery/charger design and full-fleet daily charging, repaired energy signs."""
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
import math
from collections import defaultdict
def validate_fleet_data(data,tolerance=1e-8):
 d=data['completed_model'];delta=d['delta'];counts=defaultdict(int);seen=set()
 if delta<=0 or not 0<=d['socmin']<=d['socmax']<=1: raise ValueError('Invalid SOC or time-cell domain')
 unc=data['technical_parameters']['bus_energy_consumption'];gamma=unc['uncertainty_budget_gamma'];dev=unc['max_deviation_percent']
 if gamma<0 or dev<0: raise ValueError('Invalid uncertainty parameters')
 for b in d['buses']:
  key=(b['route'],b['bus'])
  if key in seen: raise ValueError('Duplicate bus')
  seen.add(key);r=d['routes'][b['route']];counts[b['route']]+=1
  if len(b['legs'])!=2*r['trips_per_bus'] or b['legs'][-1]['terminal']!=r['origin']: raise ValueError('Incomplete round trips or final return')
  for h,leg in enumerate(b['legs']):
   terminal=r['intermediate'] if h%2==0 else r['origin']
   if leg['terminal']!=terminal or terminal not in d['terminals']: raise ValueError('Leg terminal mismatch')
   expected=leg['nominal_rate']*(r['length_km']/2)*(1+min(1,gamma)*dev)
   if not math.isfinite(leg['energy']) or leg['energy']<0 or not math.isclose(leg['energy'],expected,rel_tol=tolerance,abs_tol=tolerance): raise ValueError('Leg energy does not match stated coordinatewise upper consumption')
   start=leg['arrival'];end=leg['departure']
   if end<start: raise ValueError('Negative dwell window')
   expected_slots={j:max(0,min(end,(j+1)*delta)-max(start,j*delta)) for j in range(math.floor(start/delta),math.ceil(end/delta))}
   expected_slots={j:v for j,v in expected_slots.items() if v>tolerance};actual=dict(leg['slots'])
   if len(actual)!=len(leg['slots']) or set(actual)!=set(expected_slots) or any(not math.isclose(actual[j],v,rel_tol=tolerance,abs_tol=tolerance) for j,v in expected_slots.items()): raise ValueError('Charging cell overlaps do not exactly cover dwell window')
 for r,route in enumerate(d['routes']):
  if counts[r]!=route['fleet_size']: raise ValueError('Missing fleet buses')
 return {'passed':True,'buses':len(seen),'complete_routes':len(d['routes'])}

def solve(data,time_limit=3600):
 if "fleet_grid_seconds" in data:
  from fleet_charge import solve_full_fleet
  validate_fleet_data(data);return solve_full_fleet(data,time_limit)
 validate_fleet_data(data)
 d=data['completed_model'];m=gp.Model('P52_complete_fleet');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPFocus=1;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8
 bat=d['batteries'];fc=d['chargers'];routes=d['routes'];terms=d['terminals'];D=d['discount'];ann=lambda l:D/(1-(1+D)**(-l));obj=gp.LinExpr()
 x=m.addVars([(r,k) for r in range(len(routes)) for k in range(len(bat))],vtype=GRB.BINARY,name='battery');y=m.addVars([(t,k) for t in terms for k in range(len(fc))],vtype=GRB.BINARY,name='charger_type');num=m.addVars([(t,k) for t in terms for k in range(len(fc))],vtype=GRB.INTEGER,name='charger_count');capac={}
 for r,rt in enumerate(routes):
  m.addConstr(gp.quicksum(x[r,k] for k in range(len(bat)))==1);capac[r]=gp.quicksum(b['capacity_kwh']*x[r,k] for k,b in enumerate(bat));obj+=gp.quicksum(ann(b['lifetime_years'])*b['unit_cost_usd']*rt['fleet_size']*x[r,k] for k,b in enumerate(bat))
  for k in range(len(bat)):x[r,k].Start=int(k==max(range(len(bat)),key=lambda z:bat[z]['capacity_kwh']))
 for t in terms:
  maxn=sum(rt['fleet_size'] for rt in routes if t in [rt['origin'],rt['intermediate']]);m.addConstr(gp.quicksum(y[t,k] for k in range(len(fc)))<=1)
  for k,c in enumerate(fc):
   m.addConstr(num[t,k]<=maxn*y[t,k]);obj+=(ann(d['station_life'])*d['station_cost']+d['station_maintenance'])*y[t,k]+(ann(c['lifetime_years'])*c['unit_cost_usd']+c.get('annual_maintenance_usd',0))*num[t,k];y[t,k].Start=int(k==len(fc)-1 and maxn>0);num[t,k].Start=maxn if k==len(fc)-1 else 0
 powers=defaultdict(list);occupancy=defaultdict(list);energy=defaultdict(list);events=[];maxP=max(c['power_kw'] for c in fc)
 for b in d['buses']:
  r=b['route'];prev=d['socmax']*capac[r]
  for h,leg in enumerate(b['legs']):
   t=leg['terminal'];arrival=m.addVar(name=f'arrival[{r},{b["bus"]},{h}]');end=m.addVar(name=f'departure[{r},{b["bus"]},{h}]');m.addConstr(arrival==prev-leg['energy']);m.addConstr(arrival>=d['socmin']*capac[r]);m.addConstr(arrival<=d['socmax']*capac[r]);m.addConstr(end>=d['socmin']*capac[r]);m.addConstr(end<=d['socmax']*capac[r]);charges=[];vv=[]
   for w,duration in leg['slots']:
    key=(t,w);v=m.addVar(vtype=GRB.BINARY,name=f'charge_active[{r},{b["bus"]},{h},{w}]');p=m.addVar(ub=maxP,name=f'power[{r},{b["bus"]},{h},{w}]');m.addConstr(p<=maxP*v);m.addConstr(v<=gp.quicksum(y[t,k] for k in range(len(fc))));m.addConstr(p<=gp.quicksum(c['power_kw']*y[t,k] for k,c in enumerate(fc)));charges.append(p*duration);vv.append(v);powers[key].append(p);occupancy[key].append(v);energy[key].append(p*duration);events.append((p,duration,t,w));tar=d['peak_price'] if int(w*d['delta'])%24 in d['peak_hours'] else d['offpeak_price'];obj+=365*tar*p*duration
   z=m.addVar(vtype=GRB.BINARY,name=f'event[{r},{b["bus"]},{h}]');m.addConstr(z<=gp.quicksum(y[t,k] for k in range(len(fc))));m.addConstr(z<=gp.quicksum(vv))
   for v in vv:m.addConstr(v<=z)
   m.addConstr(end==arrival+gp.quicksum(charges),name=f'energy[{r},{b["bus"]},{h}]');prev=end
 peaks={(t,on):m.addVar(name=f'peak[{t},{on}]') for t in terms for on in [0,1]}
 for (t,w),pp in powers.items():
  m.addConstr(gp.quicksum(occupancy[t,w])<=gp.quicksum(num[t,k] for k in range(len(fc))));m.addConstr(gp.quicksum(pp)<=gp.quicksum(c['power_kw']*num[t,k] for k,c in enumerate(fc)));on=int(int(w*d['delta'])%24 in d['peak_hours']);m.addConstr(peaks[t,on]>=gp.quicksum(energy[t,w])/d['delta'])
 for t in terms:obj+=12*(d['peak_demand']*peaks[t,1]+d['offpeak_demand']*peaks[t,0])
 m.setObjective(obj);checked_optimize(m)
 return {'validation':getattr(m,'_full_constraint_validation',{'passed':False,'reason':'no_incumbent'}),'decision_values':{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},'curtailment_policy':{'rule':'actual_energy_after_cell=min(socmax*capacity,actual_energy_before_cell+planned_power*duration)','certificate':'inductive dominance of checked upper-consumption trajectory, using nonnegative realized consumption no larger than each supplied leg upper bound'},'status':'optimal' if m.Status==2 else 'time_limit' if m.SolCount else 'no_solution','objective':m.ObjVal if m.SolCount else None,'bound':m.ObjBound,'gap':m.MIPGap if m.SolCount else None,'routes':len(routes),'buses':len(d['buses']),'legs':sum(len(b['legs']) for b in d['buses']),'daily_energy_charged_kwh':sum(p.X*du for p,du,t,w in events) if m.SolCount else None,'batteries':[{'route':routes[r]['route_no'],'capacity':capac[r].getValue()} for r in range(len(routes))] if m.SolCount else []}
