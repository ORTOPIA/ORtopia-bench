"""Integrated two-stage berth/QC/yard extensive form; exact occupation projection of flow andprofile-choice variables."""
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def solve(raw):
 if raw.get("scenario_berth_model"):
  from berth_recourse import solve_port
  return solve_port(raw)
 d=raw['model_data'];V=range(len(d['ships']));B=range(len(raw['berths']));T=range(1,d['H']+1);W=range(len(d['scenarios']));m=gp.Model('P202_two_stage_complete');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPGap=.0001
 alpha=m.addVars(V,B,vtype=GRB.BINARY,name='alpha');sigma=m.addVars(V,vtype=GRB.INTEGER,name='sigma');psi=m.addVars(V,name='psi');chi=m.addVars(V,name='chi');M=raw['parameters']['M'];z=d['blocksize'];starts={};ends={};x={};qc={};objective=gp.LinExpr()
 for i in V:m.addConstr(gp.quicksum(alpha[i,b] for b in B)==1);m.addConstr(sigma[i]>=d['ships'][i]['yard_min']);objective+=d['ships'][i]['cP']*(psi[i]+chi[i])+d['cE']*sigma[i]
 m.addConstr(gp.quicksum(sigma.values())<=d['yard_blocks'])
 for w in [-1]+list(W):
  occup={(b,t):[] for b in B for t in T};qc1={t:[] for t in T};qc2={t:[] for t in T}
  for i in V:
   ship=d['ships'][i];profiles=ship['profiles'];arrival=ship['af'] if w==-1 else max(ship['af'],d['scenarios'][w]['arrival'][i]);keys=[]
   for p,prof in enumerate(profiles):
    h=prof['h']
    for b in B:
     for t in range(max(1,arrival),d['H']-h+2):
      if w==-1 and t+h-1>ship['bf']:continue
      key=i,p,b,t,w;x[key]=m.addVar(vtype=GRB.BINARY,name=f'etaBerth[{i},{p},{b},{t},{w}]');keys.append(key)
      for a in range(h):occup[b,t+a].append(x[key]);qc1[t+a].append(prof['q1'][a]*x[key]);qc2[t+a].append(prof['q2'][a]*x[key])
   m.addConstr(gp.quicksum(x[k] for k in keys)==1)
   for b in B:m.addConstr(gp.quicksum(x[k] for k in keys if k[2]==b)==alpha[i,b])
   starts[i,w]=gp.quicksum(k[3]*x[k] for k in keys);ends[i,w]=gp.quicksum((k[3]+profiles[k[1]]['h']-1)*x[k] for k in keys)
   if w==-1:m.addConstr(psi[i]>=ship['ae']-starts[i,w]);m.addConstr(chi[i]>=ends[i,w]-ship['be'])
  for b in B:
   for t in T:m.addConstr(gp.quicksum(occup[b,t])<=1)
  for t in T:
   q1=gp.quicksum(qc1[t]);q2=gp.quicksum(qc2[t]);m.addConstr(q1+q2<=min(d['qc_total'],d['power_capacity'][t-1]));m.addConstr(q1-q2<=d['floor_gap']);m.addConstr(q2-q1<=d['floor_gap']);qc[w,t]=(q1,q2)
 recovery={};share={};pi={};tau={}
 for w in W:
  sc=d['scenarios'][w]
  for i in V:
   key=i,w;recovery[key]=m.addVar(name=f'recovery_delay[{i},{w}]');share[key]=m.addVar(name=f'shared_blocks[{i},{w}]');pi[key]=m.addVar(vtype=GRB.BINARY,name=f'pi[{i},{w}]');tau[key]=m.addVar(name=f'tau[{i},{w}]');l=sc['loaded'][i];u=sc['unloaded'][i];m.addConstr(recovery[key]>=ends[i,w]-ends[i,-1]);m.addConstr(l-z*sigma[i]<=M*pi[key]);m.addConstr(l-z*sigma[i]>=M*(pi[key]-1));m.addConstr(tau[key]<=M*pi[key]);m.addConstr(tau[key]<=sigma[i]);m.addConstr(tau[key]>=sigma[i]+M*(pi[key]-1));m.addConstr(share[key]-1<=(l-z*sigma[i])/z);m.addConstr((l-z*sigma[i])/z<=share[key]);objective+=sc['prob']*(d['ships'][i]['cD']*recovery[key]+(d['dLE']-d['dLS'])*z*tau[key]+(d['dLS']-d['dLE'])*l*pi[key]+d['dLE']*l+d['dU']*u+d['cS']*share[key])
  m.addConstr(gp.quicksum(share[i,w] for i in V)<=d['yard_blocks']-gp.quicksum(sigma.values()))
 m.setObjective(objective,GRB.MINIMIZE);checked_optimize(m,);out=dict(status={2:'optimal',9:'time_limit',3:'infeasible'}.get(m.Status,str(m.Status)),objective=m.ObjVal if m.SolCount else None,bound=m.ObjBound if m.Status!=3 else None,gap=m.MIPGap if m.SolCount else None)
 if m.SolCount:
  out['validation']=m._full_constraint_validation
  out['variables']={v.VarName:v.X for v in m.getVars()}
  schedules={str(w):[dict(ship=i,berth=b,profile=p,start=t,end=t+d['ships'][i]['profiles'][p]['h']-1) for (i,p,b,t,ww),v in x.items() if ww==w and v.X>.5] for w in [-1]+list(W)};vmax=0;obj=0
  for w,sched in schedules.items():
   for b in B:
    sortedships=sorted([v for v in sched if v['berth']==b],key=lambda v:v['start'])
    for a,c in zip(sortedships,sortedships[1:]):vmax=max(vmax,a['end']+1-c['start'])
   for t in T:
    used=[v for v in sched if v['start']<=t<=v['end']];q1=sum(d['ships'][v['ship']]['profiles'][v['profile']]['q1'][t-v['start']] for v in used);q2=sum(d['ships'][v['ship']]['profiles'][v['profile']]['q2'][t-v['start']] for v in used);vmax=max(vmax,q1+q2-min(d['qc_total'],d['power_capacity'][t-1]),abs(q1-q2)-d['floor_gap'])
  for i in V:
   base=next(v for v in schedules['-1'] if v['ship']==i);obj+=d['ships'][i]['cP']*(max(0,d['ships'][i]['ae']-base['start'])+max(0,base['end']-d['ships'][i]['be']))+d['cE']*sigma[i].X
   for w in W:
    sc=d['scenarios'][w];act=next(v for v in schedules[str(w)] if v['ship']==i);l=sc['loaded'][i];obj+=sc['prob']*(d['ships'][i]['cD']*max(0,act['end']-base['end'])+d['dLE']*min(l,z*sigma[i].X)+d['dLS']*max(0,l-z*sigma[i].X)+d['dU']*sc['unloaded'][i]+d['cS']*share[i,w].X)
  out.update(schedules=schedules,exclusive_blocks={str(i):sigma[i].X for i in V},shared_blocks={str((i,w)):v.X for (i,w),v in share.items()},independent_max_resource_violation=max(0,vmax),objective_recomputed=obj,objective_difference=abs(obj-m.ObjVal),note='sharing variable continuous exactly as selected02; sourcepaper ceiling integer not silently substituted')
 return out
