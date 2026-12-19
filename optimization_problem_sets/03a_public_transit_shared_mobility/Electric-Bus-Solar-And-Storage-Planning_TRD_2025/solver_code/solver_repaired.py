"""Restored integrated bus/charger/PV/BES/linear radial-grid model; repairs documented in instance manifest."""
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

import math

def solve(raw):
 if "weather_grid" in raw:
  from solar_bus import solar_solve
  return solar_solve(raw)
 d=raw['model_data'];S=range(len(d['trips']));N=range(d['stations']);T=range(d['H']);W=range(3);K=range(len(d['charger_types']));dt=1/60;Q=d['Q'];lo=d['lower']*Q;hi=d['upper']*Q
 m=gp.Model('P173_restored_integrated');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPGap=.0001
 trips=d['trips'];arcs=[(i,j) for i in S for j in S if i!=j and trips[i]['end']+d['dh_time'][i][j]<=trips[j]['start']]
 x=m.addVars(arcs,vtype=GRB.BINARY,name='x');start=m.addVars(S,vtype=GRB.BINARY,name='start');end=m.addVars(S,vtype=GRB.BINARY,name='end');q=m.addVars(S,lb=lo,ub=hi,name='q_after');qd=m.addVars(S,lb=lo,ub=hi,name='q_depot')
 for i in S:
  m.addConstr(start[i]+gp.quicksum(x[j,i] for j in S if (j,i) in x)==1)
  m.addConstr(end[i]+gp.quicksum(x[i,j] for j in S if (i,j) in x)==1)
  m.addGenConstrIndicator(start[i],True,q[i]<=hi-d['start_energy'][i]-trips[i]['energy'])
  m.addGenConstrIndicator(end[i],True,qd[i]<=q[i]-d['end_energy'][i])
 site=m.addVars(N,vtype=GRB.BINARY,name='terminal_site');nc=m.addVars(N,K,vtype=GRB.INTEGER,ub=len(trips),name='terminal_count')
 for n in N:
  m.addConstr(gp.quicksum(nc[n,k] for k in K)<=len(trips)*site[n])
  m.addConstr(gp.quicksum(nc[n,k]*d['charger_types'][k]['power'] for k in K)<=d['station_cap'][n])
 demand={(n,t):[] for n in range(d['stations']+1) for t in T};term={};termenergy={};slots={};plug={}
 for i,j in arcs:
  n=d['trip_station'][i];times=range(trips[i]['end']+d['dh_time'][i][j],trips[j]['start'])
  for t in times:
   plug[i,j,t]=m.addVar(vtype=GRB.BINARY,name=f'plug[{i},{j},{t}]');term[i,j,t]=m.addVar(ub=d['pmax'],name=f'pTer[{i},{j},{t}]')
   m.addConstr(plug[i,j,t]<=x[i,j]);m.addConstr(plug[i,j,t]<=site[n]);m.addConstr(term[i,j,t]<=d['pmax']*plug[i,j,t]);demand[n,t].append(term[i,j,t]);slots.setdefault((n,t),[]).append(plug[i,j,t])
  termenergy[i,j]=dt*gp.quicksum(term[i,j,t] for t in times)
  m.addGenConstrIndicator(x[i,j],True,q[j]<=q[i]+termenergy[i,j]-d['dh_energy'][i][j]-trips[j]['energy'])
  m.addGenConstrIndicator(x[i,j],True,q[i]+termenergy[i,j]<=hi)
 for n,t in slots:
  m.addConstr(gp.quicksum(slots[n,t])<=gp.quicksum(nc[n,k] for k in K));m.addConstr(gp.quicksum(demand[n,t])<=gp.quicksum(nc[n,k]*d['charger_types'][k]['power'] for k in K))
 # Each end trip represents one bus. Dynamic charger assignment uses explicitly indexed physical slots.
 depot_count=m.addVars(K,vtype=GRB.INTEGER,ub=len(trips),name='depot_count');dep={};depplug={};depot=d['stations']
 for i in S:
  times=range(trips[i]['end']+d['end_time'][i],d['H'])
  for t in times:
   for k in K:
    depplug[i,k,t]=m.addVar(vtype=GRB.BINARY,name=f'depplug[{i},{k},{t}]');dep[i,k,t]=m.addVar(ub=min(d['pmax'],d['charger_types'][k]['power']),name=f'pDep[{i},{k},{t}]')
    m.addConstr(depplug[i,k,t]<=end[i]);m.addConstr(dep[i,k,t]<=min(d['pmax'],d['charger_types'][k]['power'])*depplug[i,k,t]);demand[depot,t].append(dep[i,k,t])
   m.addConstr(gp.quicksum(depplug[i,k,t] for k in K)<=end[i])
  energy=dt*gp.quicksum(dep[i,k,t] for k in K for t in times)
  m.addGenConstrIndicator(end[i],True,qd[i]+energy>=hi)
 for k in K:
  for t in T:m.addConstr(gp.quicksum(v for (i,kk,tt),v in depplug.items() if kk==k and tt==t)<=depot_count[k])
 m.addConstr(gp.quicksum(depot_count[k]*d['charger_types'][k]['power'] for k in K)<=d['depot_cap'])
 # Finite heterogeneous radial network: root0 -> each station/depot leaf; same deterministic charging decisions in three weather scenarios.
 B=range(d['stations']+1);pc=m.addVars(B,ub=d['pv_cap'],name='PVcapacity');eb=m.addVars(B,ub=d['bes_cap'],name='BEScapacity');res=m.addVars(B,vtype=GRB.BINARY,name='RESsite')
 grid={};pv={};pd={};ch={};dis={};soc={};vol={};flow={};qflow={};cap={};switch={}
 for b in B:
  m.addConstr(pc[b]<=d['pv_cap']*res[b]);m.addConstr(eb[b]<=d['bes_cap']*res[b])
  for t in T:cap[b,t]=m.addVar(ub=d['qcap'][b],name=f'Qcap[{b},{t}]')
  for w in W:
   for t in T:
    key=b,w,t;grid[key]=m.addVar(ub=d['grid_cap'][b],name=f'grid[{b},{w},{t}]');pv[key]=m.addVar(name=f'pv[{b},{w},{t}]');pd[key]=m.addVar(name=f'PVdirect[{b},{w},{t}]');ch[key]=m.addVar(name=f'BEScharge[{b},{w},{t}]');dis[key]=m.addVar(name=f'BESdischarge[{b},{w},{t}]');soc[key]=m.addVar(name=f'BESenergy[{b},{w},{t}]');switch[key]=m.addVar(vtype=GRB.BINARY,name=f'BESmode[{b},{w},{t}]');vol[key]=m.addVar(lb=.9,ub=1.05,name=f'voltage[{b},{w},{t}]');flow[key]=m.addVar(lb=-d['grid_cap'][b],ub=d['grid_cap'][b],name=f'Pflow[{b},{w},{t}]');qflow[key]=m.addVar(lb=-d['grid_cap'][b],ub=d['grid_cap'][b],name=f'Qflow[{b},{w},{t}]')
    demand_expr=gp.quicksum(demand[b,t]);m.addConstr(pv[key]<=d['pv_profile'][w][t]*pc[b]);m.addConstr(pv[key]==pd[key]+ch[key]);m.addConstr(pd[key]+dis[key]+grid[key]>=demand_expr)
    m.addConstr(soc[key]==(.5*eb[b] if t==0 else soc[b,w,t-1])+dt*d['eta_c']*ch[key]-dt/d['eta_d']*dis[key]);m.addConstr(soc[key]>=.1*eb[b]);m.addConstr(soc[key]<=.9*eb[b]);m.addConstr(ch[key]<=.5*eb[b]);m.addConstr(dis[key]<=.5*eb[b]);m.addConstr(ch[key]<=d['bes_cap']*.5*switch[key]);m.addConstr(dis[key]<=d['bes_cap']*.5*(1-switch[key]))
    # Source signed upstream-power convention (43)-(45); p^m=0 (no local conventional generators).
    m.addConstr(flow[key]==-d['base_load'][b][t]+pd[key]+dis[key]-demand_expr);m.addConstr(qflow[key]==-.33*d['base_load'][b][t]+cap[b,t]);m.addConstr(1==vol[key]-(d['r'][b]*flow[key]+d['x'][b]*qflow[key]))
   m.addConstr(soc[b,w,d['H']-1]>=.5*eb[b])
 IC=d['bus_cost']*gp.quicksum(start.values())+gp.quicksum(d['charger_types'][k]['cost']*(depot_count[k]+gp.quicksum(nc[n,k] for n in N)) for k in K)+d['pv_cost']*gp.quicksum(pc.values())+d['bes_cost']*gp.quicksum(eb.values())
 OC=dt*gp.quicksum(d['price'][t]/3*grid[b,w,t] for b in B for w in W for t in T);m.setObjective(d['PVF']*IC+OC,GRB.MINIMIZE);m.optimize()
 ans={'status':{2:'optimal',3:'infeasible',9:'time_limit'}.get(m.Status,str(m.Status)),'objective':m.ObjVal if m.SolCount else None,'bound':m.ObjBound if m.Status not in [3,4] else None,'gap':m.MIPGap if m.SolCount else None,'model_version':'source_bounds_and_index_repairs_with_physical_time_units'}
 if m.SolCount:
  ans['validation']=_validation.audit_gurobi_model(m);ans['decision_values']={v.VarName:v.X for v in m.getVars()}
  if not ans['validation']['passed']:ans['status']='validation_failed'
  ans.update(infrastructure_cost=IC.getValue(),operation_cost=OC.getValue(),buses=sum(v.X for v in start.values()),selected_links=[[i,j] for (i,j),v in x.items() if v.X>.5],terminal_chargers={str((n,k)):v.X for (n,k),v in nc.items()},depot_chargers={str(k):v.X for k,v in depot_count.items()},trip_end_SOC={str(i):q[i].X for i in S},PV_capacity={str(b):pc[b].X for b in B},BES_capacity={str(b):eb[b].X for b in B},voltage_min=min(v.X for v in vol.values()),voltage_max=max(v.X for v in vol.values()))
 return ans
