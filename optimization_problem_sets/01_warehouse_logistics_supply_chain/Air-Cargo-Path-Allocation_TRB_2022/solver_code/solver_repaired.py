import time, math
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
from selected_model_check import check_cargo

def one(d,deadline=None):
 if deadline is None:deadline=time.monotonic()+3600
 if time.monotonic()>=deadline:raise TimeoutError("Shared input budget exhausted")
 m=gp.Model('selected02_cargo_allocation');m.Params.Threads=2;m.Params.MIPGap=0
 B=d['B'];P=d['P'];L=d['L']
 if d.get('default_missing_path_cost_rule')!='q_b+c_b+10000':raise ValueError('Undefined missing cost semantics')
 if len(set(B))!=len(B) or len(set(P))!=len(P) or len(set(L))!=len(L):raise ValueError('Duplicate model indices')
 for i in L:
  if set(d['P_i'][i])!={p for p in P if i in d['path_legs'][p]}:raise ValueError('P_i and path_legs mismatch')
 keys=[(b,p) for b in B for p,c in d['c_bp'][b].items() if c<=d['q_b'][b]+d['c_b'][b]]
 z=m.addVars(keys,lb=0,vtype=GRB.INTEGER,name='z');v=m.addVars(B,lb=0,vtype=GRB.INTEGER,name='v');byb={b:[] for b in B};byl={i:[] for i in L}
 for b,p in keys:
  byb[b].append(p)
  for i in d['path_legs'][p]:byl[i].append((b,p))
 for b in B:m.addConstr(gp.quicksum(z[b,p] for p in byb[b])+v[b]==d['D_b'][b],name='demand_'+b)
 for i in L:m.addConstr(gp.quicksum(z[key] for key in byl[i])<=d['Cap_i'][i],name='capacity_'+i)
 obj=gp.quicksum((d['q_b'][b]-d['c_bp'][b][p])*z[b,p] for b,p in keys)-gp.quicksum(d['c_b'][b]*v[b] for b in B);m.setObjective(obj,GRB.MAXIMIZE)
 for key in keys:z[key].Start=0
 for b in B:v[b].Start=d["D_b"][b]
 m.Params.TimeLimit=max(0.,deadline-time.monotonic());checked_optimize(m)
 ret={'status':{2:'optimal',3:'infeasible',9:'time_limit'}.get(m.Status,str(m.Status)),'objective':m.ObjVal if m.SolCount else None}
 if m.SolCount:
  allocation={(b,p):q.X for (b,p),q in z.items()};unserved={b:v[b].X for b in B}
  ret['validation']=check_cargo(d,allocation,unserved,m.ObjVal)
  ret['coded_model_validation']=m._full_constraint_validation
  ret['unserved_by_order']=unserved
  if not ret['validation']['passed']:raise ValueError('Selected cargo model check failed')
  ret.update(bound=m.ObjBound,gap=m.MIPGap,served_pallets=sum(q.X for q in z.values()),unserved_pallets=sum(q.X for q in v.values()),allocation={f'{b},{p}':q.X for (b,p),q in z.items() if q.X>.5},demand_residual=max(abs(sum(z[b,p].X for p in byb[b])+v[b].X-d['D_b'][b]) for b in B),capacity_violation=max([0]+[sum(z[key].X for key in byl[i])-d['Cap_i'][i] for i in L]),objective_recomputed=obj.getValue())
 m.dispose()
 return ret

def solve(data,time_limit=3600):
 if not math.isfinite(time_limit) or time_limit<=0:raise ValueError('Positive finite budget required')
 started=time.monotonic();deadline=started+min(3600.,time_limit);cases=[];items=data['test_cases']
 for idx,c in enumerate(items):
  now=time.monotonic();case_deadline=min(deadline,now+max(0.,deadline-now)/(len(items)-idx))
  try:answer=one(c['model_data'],case_deadline)
  except TimeoutError:answer={'status':'time_limit_no_complete_solution','objective':None,'validation':{'passed':False}}
  cases.append(dict(case_id=c['case_id'],**answer))
 passed=bool(cases) and len(cases)==len(items) and all(c.get('validation',{}).get('passed') is True for c in cases)
 return {'status':'case_results','objective':None,'cases':cases,'validation':{'passed':passed,'case_count':len(cases),'case_ids':[c['case_id'] for c in cases],'complete_for_selected_tex':passed},'time_limit_seconds':min(3600.,time_limit),'runtime_seconds':time.monotonic()-started}
if __name__=='__main__':
 import json,sys
 print(json.dumps(solve(json.load(open(sys.argv[1],encoding='utf-8'))),indent=2))
