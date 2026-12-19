"""P28: path-frequency MILP; source (1),(9)-(15),(19)-(34),(55).
Uses algebraically exact strong-duality revenue, not the incomplete extracted objective.
"""
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
def validate_path_domain(data):
 d=data['completed_model']; arcs=d['arcs']; outgoing={}
 if d['T'] != 720: raise ValueError('TeX monthly period T must equal 720 hours')
 for a,v in enumerate(arcs):
  f=v['frequencies']
  if not f or len(f)!=len(set(f)) or any(not isinstance(i,int) or isinstance(i,bool) or i<=0 for i in f): raise ValueError('Frequency grid must consist of distinct positive integers')
  outgoing.setdefault(v['origin'],[]).append((a,v['destination']))
 for k,s in enumerate(d['shipments']):
  if s['q']<=0 or s['outside']<=0 or (s['competitor_available'] and s['competitor_generalized']<=0): raise ValueError('Positive demand and outside/competitor costs required')
  def walk(node,seen,seq):
   if node==s['destination']:
    yield tuple(seq); return
   for a,nxt in outgoing.get(node,[]):
    if nxt not in seen: yield from walk(nxt,seen|{nxt},seq+[a])
  expected=set(walk(s['origin'],{s['origin']},[])); actual=[tuple(p['arcs']) for p in s['paths']]
  if len(actual)!=len(set(actual)) or set(actual)!=expected: raise ValueError(f'Shipment {k} path set is not exactly all simple supplied-network paths')
 return {'passed':True,'shipments':len(d['shipments'])}

def solve(data,time_limit=3600):
 if data.get("shipment_population"):
  from freight_orders import solve_freight_orders
  return solve_freight_orders(data,freight_source_solve,time_limit)
 return freight_source_solve(data,time_limit)
def freight_source_solve(data,time_limit=3600,return_model=False):
 validate_path_domain(data)
 d=data['completed_model']; arcs=d['arcs']; ships=d['shipments']; m=gp.Model('P28_frequency_equilibrium');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8
 B={(a,i):m.addVar(vtype=GRB.BINARY,name=f'frequency[{a},{i}]') for a,v in enumerate(arcs) for i in v['frequencies']}
 freq={a:gp.quicksum(i*B[a,i] for i in v['frequencies']) for a,v in enumerate(arcs)}
 wait={a:gp.quicksum((0 if v['mode']=='truck' else d['T']/(2*i))*B[a,i] for i in v['frequencies']) for a,v in enumerate(arcs)}
 for a,v in enumerate(arcs):m.addConstr(gp.quicksum(B[a,i] for i in v['frequencies'])==1,name=f'one_frequency[{a}]')
 loads={a:gp.LinExpr() for a in range(len(arcs))}; profit=gp.LinExpr(); records=[]
 for k,s in enumerate(ships):
  q=s['q']; U=s['outside']; C=s['competitor_generalized']; lam=m.addVar(lb=0,ub=U,name=f'dual[{k}]');zo=m.addVar(ub=q,name=f'outside[{k}]');bo=m.addVar(vtype=GRB.BINARY,name=f'outside_active[{k}]')
  m.addConstr(zo<=q*bo);m.addConstr(U-lam<=U*(1-bo));flows=[zo];profit+=q*lam-U*zo
  if s['competitor_available']:
   zc=m.addVar(ub=q,name=f'competitor[{k}]');bc=m.addVar(vtype=GRB.BINARY,name=f'competitor_active[{k}]');m.addConstr(lam<=C);m.addConstr(zc<=q*bc);m.addConstr(C-lam<=C*(1-bc));flows.append(zc);profit-=C*zc
  for l,p in enumerate(s['paths']):
   z=m.addVar(ub=q,name=f'flow[{k},{l}]');price=m.addVar(ub=U,name=f'price[{k},{l}]');f=m.addVar(vtype=GRB.BINARY,name=f'path_active[{k},{l}]');flows.append(z);m.addConstr(z<=q*f)
   wt=gp.quicksum(wait[a] for a in p['arcs']); gc=s['vot']*(p['time']+wt)+s['vor']*p['unreliability_time']; cost=price+gc
   m.addConstr(lam<=cost); big=U+s['vot']*(p['time']+sum(max(0 if arcs[a]['mode']=='truck' else d['T']/(2*i) for i in arcs[a]['frequencies']) for a in p['arcs']))+s['vor']*p['unreliability_time'];m.addConstr(cost-lam<=big*(1-f))
   maxwait=sum(max(0 if arcs[a]['mode']=='truck' else d['T']/(2*i) for i in arcs[a]['frequencies']) for a in p['arcs']);m.addConstr(p['time']+wt<=s['deadline']+(p['time']+maxwait)*(1-f),name=f'deadline[{k},{l}]')
   profit-=(s['vot']*p['time']+s['vor']*p['unreliability_time']+p['variable_cost'])*z
   for a in p['arcs']:
    loads[a]+=z
    for i in arcs[a]['frequencies']:
     if arcs[a]['mode']=='truck':continue
     gamma=m.addVar(ub=q,name=f'flow_frequency[{k},{l},{a},{i}]');m.addConstr(gamma<=z);m.addConstr(gamma<=q*B[a,i]);m.addConstr(gamma>=z-q*(1-B[a,i]));profit-=(s['vot']+d['W'])*d['T']/(2*i)*gamma
   records.append((k,l,z,price,f))
  m.addConstr(gp.quicksum(flows)==q,name=f'demand[{k}]')
 for a,v in enumerate(arcs):m.addConstr(loads[a]<=v['capacity']*freq[a],name=f'capacity[{a}]');profit-=v['fixed_cost']*freq[a]+d['Psi']*(v['capacity']*freq[a]-loads[a])
 m.setObjective(profit,GRB.MAXIMIZE)
 if return_model:return m
 checked_optimize(m)
 return {'validation':getattr(m, '_full_constraint_validation', {'passed':False,'reason':'no_incumbent'}),'decision_values':{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},'status':'optimal' if m.Status==2 else 'time_limit' if m.SolCount else 'no_solution','objective':m.ObjVal if m.SolCount else None,'bound':m.ObjBound,'gap':m.MIPGap if m.SolCount else None,'shipments':len(ships),'all_simple_paths_enumerated':True,'served_lsi':sum(z.X for _,_,z,_,_ in records) if m.SolCount else None,'paths':[{'shipment':k,'path':l,'flow':z.X,'price':p.X} for k,l,z,p,f in records if m.SolCount and z.X>1e-7]}
