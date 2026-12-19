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


"""Exact FIFO state enumeration and integer route selection for documented repaired Fix,Prof model."""
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
import math,heapq,bisect,time
from selected_model_check import check_routes

def travel(distance,t,zones):
 rem=distance;start=t
 for lo,up,speed in zones:
  if t>=up:continue
  available=(up-t)*speed
  if rem<=available+1e-10:return t+rem/speed-start
  rem-=available;t=up
 return t+rem/zones[-1][2]-start

def solve_case(d,deadline=None):
 if deadline is None:deadline=time.monotonic()+3600
 if d.get("reservation_encoding")=="two_appointments_v1":
   from reservation_routes import solve_master
   return solve_master(d,deadline,_case_seconds_left,_solver_memory_gb,travel,check_routes)
 def checkpoint():
  if time.monotonic()>=deadline:raise TimeoutError("Shared input budget exhausted during route enumeration")
 checkpoint()
 n=d['n'];N=d['nodes'];last=2*n+1;dist=d['distance'];zones=d['zones'];Q=d['Q'];allmask=(1<<n)-1
 if len(zones)!=7 or zones[0][0]!=0 or any(not (math.isfinite(lo) and math.isfinite(up) and math.isfinite(v) and up>lo and v>0) for lo,up,v in zones) or any(zones[k][1]!=zones[k+1][0] for k in range(len(zones)-1)):raise ValueError('Seven contiguous positive speed zones starting at zero required')
 if d['ct']<0:raise ValueError('Nonnegative time cost required for exact FIFO dominance')
 if any(N[n+j]['q']!=-N[j]['q'] for j in range(1,n+1)) or N[0]['q']!=0 or N[last]['q']!=0:raise ValueError('Pickup/delivery loads must match and depot loads must be zero')
 # p=pickup mask, f=delivery mask. All transitions add one bit: finite acyclic label graph.
 labels={(0,0,0):0.};pred={};layers={(0,0,0)};routes={};maxwidth=0
 if not N[0]['e']<=-N[0]['s']<=N[0]['l']:layers=set()
 for depth in range(2*n+1):
  checkpoint()
  following=set();maxwidth=max(maxwidth,len(layers))
  for state in layers:
   checkpoint()
   picked,delivered,i=state;t=labels[state];load=sum(N[j+1]['q'] for j in range(n) if (picked>>j)&1 and not (delivered>>j)&1)
   if picked==delivered and delivered:
    sink_start=max(N[last]['e'],t+travel(dist[i][last],t,zones));ret=sink_start+N[last]['s']
    if sink_start<=N[last]['l']+1e-8 and (delivered not in routes or ret<routes[delivered][0]):routes[delivered]=(ret,state)
   for j in range(n):
    b=1<<j
    if not picked&b:
     node=j+1
     if load+N[node]['q']>Q+1e-9:continue
     ns=(picked|b,delivered,node)
    elif not delivered&b:node=n+j+1;ns=(picked,delivered|b,node)
    else:continue
    start=max(N[node]['e'],t+travel(dist[i][node],t,zones))
    if start>N[node]['l']+1e-8:continue
    nt=start+N[node]['s']
    if nt<labels.get(ns,float('inf'))-1e-9:labels[ns]=nt;pred[ns]=state;following.add(ns)
  layers=following
  if not layers:break
 m=gp.Model('P415_exact_route_master_'+d['case_id']);m.Params.Threads=2;m.Params.MIPGap=0
 vals={mask:sum(N[j+1]['profit'] for j in range(n) if mask>>j&1)-d['ct']*ret-d['fixed'] for mask,(ret,state) in routes.items()}
 z=m.addVars(list(routes),vtype=GRB.BINARY,name='route');m.addConstr(gp.quicksum(z.values())<=d['K'])
 for j in range(n):m.addConstr(gp.quicksum(z[mask] for mask in routes if mask>>j&1)<=1)
 m.setObjective(gp.quicksum(vals[mask]*z[mask] for mask in routes),GRB.MAXIMIZE)
 for zz in z.values():zz.Start=0
 m.Params.TimeLimit=max(0.,deadline-time.monotonic());checked_optimize(m)
 out=dict(case_id=d['case_id'],status={2:'optimal',9:'time_limit',3:'infeasible'}.get(m.Status,str(m.Status)),objective=m.ObjVal if m.SolCount else None,bound=m.ObjBound,gap=m.MIPGap if m.SolCount else None,labels_explored=len(labels),nonempty_served_subsets=len(routes),model_version='source_intent_repair_Fix_Prof_with_depot_time_and_all_segment_domains',enumeration_complete=True)
 if m.SolCount:
  selected=[];seen=set();maxvio=0.;obj=0
  for mask in routes:
   if z[mask].X<.5:continue
   ret,state=routes[mask];seq=[]
   while state!=(0,0,0):seq.append(state[2]);state=pred[state]
   seq=[0]+list(reversed(seq))+[last];route_time=0.;load=0;events=[];profit=0
   for a,b in zip(seq,seq[1:]):
    arrival=route_time+travel(dist[a][b],route_time,zones);service=max(N[b]['e'],arrival);route_time=service+N[b]['s'];load+=N[b]['q'];maxvio=max(maxvio,service-N[b]['l'],load-Q,-load);events.append(dict(node=b,arrival=arrival,service_start=service,departure=route_time,load=load))
    if 1<=b<=n:
     assert b not in seen;seen.add(b);profit+=N[b]['profit']
   obj+=profit-d['ct']*route_time-d['fixed'];selected.append(dict(sequence=seq,events=events,profit=profit,return_time=route_time))
  out['validation']=check_routes(d,selected,m.ObjVal)
  out['coded_model_validation']=m._full_constraint_validation
  out['variables']={v.VarName:v.X for v in m.getVars()}
  if not out['validation']['passed']:raise ValueError('Full selected route constraints failed')
  out.update(routes=selected,served_requests=len(seen),objective_recomputed=obj,max_route_violation=max(0,maxvio),route_objective_difference=abs(obj-m.ObjVal))
 m.dispose()
 return out

def solve(raw,time_limit=3600):
 if not math.isfinite(time_limit) or time_limit<=0:raise ValueError('Positive finite budget required')
 started=time.monotonic();deadline=started+min(3600.,time_limit);cases=[];items=raw['model_cases']
 for idx,d in enumerate(items):
  now=time.monotonic();case_deadline=min(deadline,now+max(0.,deadline-now)/(len(items)-idx))
  try:answer=solve_case(d,case_deadline)
  except TimeoutError:answer={'case_id':d['case_id'],'status':'time_limit_no_complete_solution','objective':None,'validation':{'passed':False},'enumeration_complete':False}
  cases.append(answer)
 passed=bool(cases) and len(cases)==len(items) and all(c.get('validation',{}).get('passed') is True for c in cases)
 return {'status':'case_results','objective':None,'cases':cases,'validation':{'passed':passed,'case_count':len(cases),'case_ids':[c['case_id'] for c in cases],'complete_for_selected_tex':passed},'time_limit_seconds':min(3600.,time_limit),'runtime_seconds':time.monotonic()-started}
