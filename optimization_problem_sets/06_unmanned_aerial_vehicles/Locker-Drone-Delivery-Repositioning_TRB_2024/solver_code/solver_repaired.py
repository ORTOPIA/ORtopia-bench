from complete_locker_check import check_solution
import time
from constraint_validation import checked_optimize
import argparse,json,math,pathlib,collections,itertools
import gurobipy as gp
from gurobipy import GRB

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


def solve(d,limit=3600):
    if d.get("distance_encoding")=="euclidean_locker_coordinates":
        _begin_case_budget(limit)
        from locker_connectivity import solve_locker
        return solve_locker(d,_case_seconds_left,_solver_memory_gb)
    deadline=time.monotonic()+3600
    V=d['nodes'];E=[(i,j) for i in V for j in V if i!=j];tasks=d['tasks'];cap=d['capacity'];initial=d['initial'];dist=d['distance_km']
    df={v:sum(t['origin']==v for t in tasks)-sum(t['destination']==v for t in tasks) for v in V}
    m=gp.Model('P408_source_degree_parking');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPGap=0
    x=m.addVars(E,lb=0,vtype=GRB.INTEGER,name='empty');m.setObjective(gp.quicksum(dist[str(i)][str(j)]*x[i,j] for i,j in E))
    for v in V:
        degree=df[v]+gp.quicksum(x[i,j]*((i==v)-(j==v)) for i,j in E)
        m.addConstr(degree>=initial[str(v)]-cap[str(v)]);m.addConstr(degree<=initial[str(v)])
    # Exhaustively impose connectivity-to-an-active-component cuts (6 nodes).
    inactive=[v for v in V if initial[str(v)]==0]
    for n in range(1,len(inactive)+1):
        for subset in itertools.combinations(inactive,n):
            W=set(subset)
            if not any((t['origin'] in W)!=(t['destination'] in W) for t in tasks) and any(t['origin'] in W or t['destination'] in W for t in tasks):
                m.addConstr(gp.quicksum(x[i,j] for i,j in E if (i in W)!=(j in W))>=1)
    checked_optimize(m)
    result={'status':'optimal' if m.Status==2 else 'time_limit','objective_value':None,'method':'Gurobi integer graph model plus schedule construction'}
    if not m.SolCount:return result
    empty=[{'origin':i,'destination':j,'task_id':None} for i,j in E for z in range(round(x[i,j].X))]
    legs=[dict(t,task_id=t['id']) for t in tasks]+empty
    positions={i:next(v for v in V if sum(initial[str(u)] for u in V[:V.index(v)+1])>i) for i in range(sum(initial.values()))}
    state={int(v):a for v,a in initial.items()};schedule=[];clock=0.
    # Search a serial execution of the optimal leg multiset. Serial flights may
    # increase completion time but leave the optimized distance unchanged.
    def dfs(left,loc):
        if time.monotonic()>=deadline:raise TimeoutError("3600-second instance search budget exhausted")
        if not left:return []
        for n,e in enumerate(left):
            a,b=e['origin'],e['destination']
            if loc[a]>0 and loc[b]<cap[str(b)]:
                nxt=loc.copy();nxt[a]-=1;nxt[b]+=1;tail=dfs(left[:n]+left[n+1:],nxt)
                if tail is not None:return [e]+tail
        return None
    order=dfs(legs,state)
    if order is None:raise ValueError('No parking-feasible schedule for graph optimum')
    for e in order:
        a,b=e['origin'],e['destination'];drone=next(k for k,v in positions.items() if v==a);ready=max(clock,e.get('ready_time',0));loading=d['loading_unloading_seconds'] if e['task_id'] is not None else 0
        dep=ready+loading;arr=dep+1000*dist[str(a)][str(b)]/d['speed_mps'];end=arr+loading
        schedule.append(dict(e,drone=drone,start_loading=ready,departure=dep,arrival=arr,service_end=end,distance_km=dist[str(a)][str(b)]));positions[drone]=b;clock=end
    # Independently replay every flight, parking inventory and task.
    counts={int(v):a for v,a in initial.items()};last={k:0. for k in positions};loc={i:next(v for v in V if sum(initial[str(u)] for u in V[:V.index(v)+1])>i) for i in positions};issues=[];done=[]
    for e in schedule:
        a,b,k=e['origin'],e['destination'],e['drone']
        if loc[k]!=a or last[k]>e['start_loading']+1e-8 or counts[b]>=cap[str(b)]:issues.append('position/time/parking')
        counts[a]-=1;counts[b]+=1;loc[k]=b;last[k]=e['service_end']
        if e['task_id'] is not None:done.append(e['task_id'])
    if sorted(done)!=sorted(t['id'] for t in tasks):issues.append('task coverage')
    value=sum(e['distance_km'] for e in schedule if e['task_id'] is None)
    if abs(value-m.ObjVal)>1e-7:issues.append('objective')
    for v in V:
        degree=df[v]+sum(((i==v)-(j==v))*round(x[i,j].X) for i,j in E)
        if not initial[str(v)]-cap[str(v)]<=degree<=initial[str(v)]:issues.append('degree')
    result.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,empty_distance_km=value,total_distance_km=sum(e['distance_km'] for e in schedule),schedule=schedule,validation={'passed':not issues,'tasks_served':len(done),'parking_capacity_checked':True,'degree_constraints_checked':True,'issues':issues})
    operational=check_solution(d,result)
    result['validation']['complete_operational_check']=operational
    result['validation']['passed']=result['validation']['passed'] and operational['passed']
    result['decision_values']={v.VarName:float(v.X) for v in m.getVars()}
    result['full_constraint_validation']=m._full_constraint_validation
    result['validation']['passed']=result['validation']['passed'] and m._full_constraint_validation['passed']
    if not result['validation']['passed']:raise ValueError('Complete model constraint validation failed')
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args();r=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),'utf-8')
