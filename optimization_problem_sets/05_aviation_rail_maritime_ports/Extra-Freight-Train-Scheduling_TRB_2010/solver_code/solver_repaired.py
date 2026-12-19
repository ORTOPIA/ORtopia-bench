"""One-minute integer timetable formulation equivalent to path flow on the completed finite route network."""
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
import itertools

def check_safety(actual,dep_gap,arr_gap,opp_gap):
 import math
 errors=[];maximum=0.;checked=0
 try:
  for item in actual:
   for k in ('train','a','b','departure','arrival'):
    if k not in item:raise ValueError('Missing segment field '+k)
   if not all(isinstance(item[k],(int,float)) and math.isfinite(item[k]) for k in ('departure','arrival')):raise ValueError('Nonfinite segment time')
  for a,b in itertools.combinations(actual,2):
   if a['train']==b['train'] or {a['a'],a['b']}!={b['a'],b['b']}:continue
   checked+=1
   if a['a']==b['a']:
    violation=min(max(dep_gap-b['departure']+a['departure'],arr_gap-b['arrival']+a['arrival']),max(dep_gap-a['departure']+b['departure'],arr_gap-a['arrival']+b['arrival']))
   else:violation=min(a['arrival']+opp_gap-b['departure'],b['arrival']+opp_gap-a['departure'])
   maximum=max(maximum,violation)
   if violation>1e-5:errors.append({'trains':[a['train'],b['train']],'violation':violation})
 except (KeyError,TypeError,ValueError) as exc:return {'passed':False,'errors':[str(exc)]}
 return {'passed':not errors,'checked_pairs':checked,'max_violation':maximum,'errors':errors[:100],'scope':'all actual freight/fixed and fixed/fixed segment safety pairs'}

"""Per-instance native solve deadline, shared by building, retries and solver children."""
import os as _budget_os
import time as _budget_time


def _begin_case_budget(seconds):
    if not 0 < seconds <= 3600:
        raise ValueError("The per-instance time limit must be in (0, 3600] seconds")
    _budget_os.environ["BENCHMARK_CASE_DEADLINE"] = str(_budget_time.monotonic() + seconds)


def _case_seconds_left():
    end = _budget_os.environ.get("BENCHMARK_CASE_DEADLINE")
    if end is None:
        return 3600.
    remaining = float(end) - _budget_time.monotonic()
    if remaining <= 0:
        raise TimeoutError("The per-instance time limit was reached")
    return remaining


def _solver_memory_gb():
    # Gurobi's soft limit protects one machine's physically available memory
    # and Windows commit headroom, while retaining an available incumbent.
    if _budget_os.name == "nt":
        import ctypes
        from ctypes import wintypes
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length",wintypes.DWORD),("load",wintypes.DWORD),
                        *[(k,ctypes.c_ulonglong) for k in ("physical","free_physical","commit","free_commit","virtual","free_virtual","extended")]]
        state=MemoryStatus()
        state.length=ctypes.sizeof(state)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
            raise OSError("GlobalMemoryStatusEx failed")
        available=min(state.free_physical,state.free_commit)
    else:
        available=_budget_os.sysconf("SC_AVPHYS_PAGES")*_budget_os.sysconf("SC_PAGE_SIZE")
    # Leave one fifth for the serialized result, independent checks and host process.
    return max(0.01,0.8*available/1e9)


def solve(raw):
 if raw.get("corridor_encoding")=="competing_one_day_requests_v1":
  from freight_slots import solve_sparse
  return solve_sparse(raw,_case_seconds_left,_solver_memory_gb)
 trains=raw['model_data']['trains'];fixed=raw['model_data']['fixed_segments'];edges=raw['model_data']['edges'];gap=raw['安全间隔'];dep_gap=gap['同向最小发车间隔'];arr_gap=gap['同向最小到达间隔'];opp_gap=gap['反向最小占用间隔'];H=1440;M=max(3000,H+max([0,dep_gap,arr_gap,opp_gap])+max([H]+[max(x['departure'],x['arrival']) for x in fixed]))
 m=gp.Model('P416_completed24trains');m.Params.Threads=2;m.Params.TimeLimit=_case_seconds_left();m.Params.MIPGap=.0001;m.Params.MIPFocus=1
 y={};depart={};arrive={};dwell={};shift={};runs=[];objective=gp.LinExpr()
 for j,tr in enumerate(trains):
  choices=[]
  for r,path in enumerate(tr['routes']):
   key=j,r;y[key]=m.addVar(vtype=GRB.BINARY,name=f'select[{j},{r}]');choices.append(y[key]);shift[key]=m.addVar(name=f'shift[{j},{r}]');events=[];extra=[]
   for e,(a,b) in enumerate(zip(path,path[1:])):
    k=j,r,e;depart[k]=m.addVar(vtype=GRB.INTEGER,ub=H,name=f'depart[{j},{r},{e}]');arrive[k]=m.addVar(vtype=GRB.INTEGER,ub=H,name=f'arrive[{j},{r},{e}]');m.addConstr(depart[k]<=H*y[key]);m.addConstr(arrive[k]==depart[k]+edges[a+b]['time']*y[key])
    if e==0:
     m.addConstr(depart[k]>=max(0,tr['ideal']-tr['maxshift'])*y[key]);m.addConstr(depart[k]<=min(H,tr['ideal']+tr['maxshift'])*y[key]);m.addConstr(shift[key]>=depart[k]-tr['ideal']*y[key]);m.addConstr(shift[key]>=tr['ideal']*y[key]-depart[k]);m.addConstr(shift[key]<=tr['maxshift']*y[key])
    else:
     dwell[k]=m.addVar(vtype=GRB.INTEGER,name=f'dwell[{j},{r},{e}]');minimum=tr['stops'].get(a,0);maximum=minimum+tr['extra'].get(a,0);m.addConstr(dwell[k]>=minimum*y[key]);m.addConstr(dwell[k]<=maximum*y[key]);m.addConstr(depart[k]==arrive[j,r,e-1]+dwell[k]);extra.append(dwell[k]-minimum*y[key])
    runs.append(dict(key=k,train=j,route=r,a=a,b=b,dep=depart[k],arr=arrive[k],active=y[key]))
   reroute=sum(edges[a+b]['time'] for a,b in zip(path,path[1:]))-tr['idealtravel'];objective+=tr['profit']*y[key]-tr['shiftcost']*shift[key]-tr['stopcost']*gp.quicksum(extra)-tr['detourcost']*reroute*y[key]
  m.addConstr(gp.quicksum(choices)<=1)
 # Pair disjunctions are exact integer equivalents of all incompatible-node/clique restrictions9-11.
 conflicts=0
 for a,b in itertools.combinations(runs,2):
  if a['train']==b['train'] or set([a['a'],a['b']])!=set([b['a'],b['b']]):continue
  order=m.addVar(vtype=GRB.BINARY,name=f'order[{conflicts}]');inactive=M*(2-a['active']-b['active'])
  if a['a']==b['a']:
   m.addConstr(b['dep']>=a['dep']+dep_gap-M*(1-order)-inactive);m.addConstr(b['arr']>=a['arr']+arr_gap-M*(1-order)-inactive);m.addConstr(a['dep']>=b['dep']+dep_gap-M*order-inactive);m.addConstr(a['arr']>=b['arr']+arr_gap-M*order-inactive)
  else:
   m.addConstr(b['dep']>=a['arr']+opp_gap-M*(1-order)-inactive);m.addConstr(a['dep']>=b['arr']+opp_gap-M*order-inactive)
  conflicts+=1
 for a in runs:
  for p,b in enumerate(fixed):
   if set([a['a'],a['b']])!=set([b['a'],b['b']]):continue
   order=m.addVar(vtype=GRB.BINARY,name=f'fixed_order[{conflicts}]');inactive=M*(1-a['active'])
   if a['a']==b['a']:
    m.addConstr(b['departure']>=a['dep']+dep_gap-M*(1-order)-inactive);m.addConstr(b['arrival']>=a['arr']+arr_gap-M*(1-order)-inactive);m.addConstr(a['dep']>=b['departure']+dep_gap-M*order-inactive);m.addConstr(a['arr']>=b['arrival']+arr_gap-M*order-inactive)
   else:
    m.addConstr(b['departure']>=a['arr']+opp_gap-M*(1-order)-inactive);m.addConstr(a['dep']>=b['arrival']+opp_gap-M*order-inactive)
   conflicts+=1
 m.setObjective(objective,GRB.MAXIMIZE);checked_optimize(m);ans=dict(status={2:'optimal',9:'time_limit',3:'infeasible'}.get(m.Status,str(m.Status)),objective=m.ObjVal if m.SolCount else None,bound=m.ObjBound if m.Status!=3 else None,gap=m.MIPGap if m.SolCount else None,total_freight_requests=len(trains),fixed_passenger_trains=len(set(x['train'] for x in fixed)),conflict_disjunctions=conflicts)
 if m.SolCount:
  selected=[];actual=list(fixed);obj=0.;maxvio=0
  for (j,r),v in y.items():
   if v.X<.5:continue
   tr=trains[j];seg=[];stopextra=0
   for item in runs:
    if item['train']==j and item['route']==r:
     a=dict(train=tr['id'],a=item['a'],b=item['b'],departure=item['dep'].X,arrival=item['arr'].X);seg.append(a);actual.append(a)
   for a,b in zip(seg,seg[1:]):stopextra+=b['departure']-a['arrival']-tr['stops'].get(b['a'],0)
   value=tr['profit']-tr['shiftcost']*shift[j,r].X-tr['stopcost']*stopextra-tr['detourcost']*(sum(a['arrival']-a['departure'] for a in seg)-tr['idealtravel']);obj+=value;selected.append(dict(train=tr['id'],route=tr['routes'][r],segments=seg,profit=value,shift=shift[j,r].X))
  violations=[]
  for a,b in itertools.combinations(actual,2):
   if a['train']==b['train'] or set([a['a'],a['b']])!=set([b['a'],b['b']]):continue
   if a['a']==b['a']:
    v=min(max(dep_gap-(b['departure']-a['departure']),arr_gap-(b['arrival']-a['arrival'])),max(dep_gap-(a['departure']-b['departure']),arr_gap-(a['arrival']-b['arrival'])))
   else:v=min(a['arrival']+opp_gap-b['departure'],b['arrival']+opp_gap-a['departure'])
   maxvio=max(maxvio,v)
   if v>1e-5:violations.append([a,b,v])
  ans['safety_validation']=check_safety(actual,dep_gap,arr_gap,opp_gap)
  if not ans['safety_validation']['passed']:raise ValueError('Independent all-train safety check failed')
  ans['validation']=m._full_constraint_validation
  ans['variables']={v.VarName:v.X for v in m.getVars()}
  if violations or abs(obj-m.ObjVal)>1e-4:raise ValueError('Full timetable safety/objective check failed, including fixed passenger pairs')
  ans.update(scheduled_freight=len(selected),schedules=selected,objective_recomputed=obj,objective_difference=abs(obj-m.ObjVal),max_safety_violation=max(0,maxvio),safety_violations=violations)
 return ans
