
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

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


def solve(data):
    if data.get("arc_encoding")=="two_waves_designated_charge_copy":
        from bus_wave_charging import solve_waves
        if data.get("time_limit_seconds") is not None:_begin_case_budget(min(float(data["time_limit_seconds"]),_case_seconds_left()))
        return solve_waves(data,_case_seconds_left,_solver_memory_gb)
    V=unique(data["trips"],"trips");R=unique(data["charging_copies"],"charging_copies")
    o,e="__start","__end";N=V+R
    if len(set(N+[o,e]))!=len(N)+2 or len(R)<len(V):raise ValueError("Distinct identifiers and at least one charge copy per trip required")
    Q=number(data["battery_capacity"],"battery_capacity",0,strict=True)
    g=number(data["charge_rate"],"charge_rate",0,strict=True)
    cf=number(data["vehicle_cost"],"vehicle_cost",0);fleet=number(data["fleet_size"],"fleet_size",0,integer=True)
    a={i:number(data["trip"][i]["start"],"trip.start",0) for i in V}
    b={i:number(data["trip"][i]["end"],"trip.end",a[i]) for i in V}
    u={i:number(data["trip"][i]["energy"],"trip.energy",0) for i in V}
    h={i:number(data["trip"][i]["safe_energy"],"trip.safe_energy",0) for i in V}
    A=[tuple(map(str,p)) for p in data["arcs"]]
    allowed={(o,i) for i in V}|{(i,j) for i in V for j in V if i!=j}|{(i,j) for i in V for j in R}|{(i,j) for i in R for j in V}|{(i,e) for i in V}
    if len(set(A))!=len(A) or not set(A)<=allowed:raise ValueError("Invalid or repeated arc")
    t={(i,j):number(data["travel_time"][i][j],"travel_time",0) for i,j in A}
    d={(i,j):number(data["travel_energy"][i][j],"travel_energy",0) for i,j in A}
    breaks=[number(v,"tariff_break",0) for v in data["tariff_breaks"]]
    rates=[number(v,"cost rate",0) for v in data["cost_rates"]]
    if len(breaks)!=len(rates)+1 or breaks[0]!=0 or any(y<=x for x,y in zip(breaks,breaks[1:])):raise ValueError("Tariff intervals must partition [0, horizon]")
    horizon=max(b.values())+max([0]+list(t.values()))+Q/g
    if breaks[-1]<horizon:raise ValueError("Tariff must cover every possible charging interval")
    cumulative=[0]
    for k,r in enumerate(rates):cumulative.append(cumulative[-1]+r*(breaks[k+1]-breaks[k]))
    def integral(x):
        return sum(r*max(0,min(x,breaks[k+1])-breaks[k]) for k,r in enumerate(rates))
    model=gp.Model("P0348_complete_time_of_use");model.Params.OutputFlag=0
    x=model.addVars(A,vtype=GRB.BINARY,name="x");q=model.addVars(N,lb=0,ub=Q,name="q")
    # Single-commodity connectivity gives the exact depot-chain condition even
    # for zero-duration degenerate inputs.
    flow=model.addVars(A,lb=0,name="connectivity_flow")
    for i,j in A:model.addConstr(flow[i,j]<=len(N)*x[i,j])
    for i in N:
        out=gp.quicksum(x[i,j] for ii,j in A if ii==i);inc=gp.quicksum(x[j,i] for j,jj in A if jj==i)
        model.addConstr(out==inc)
        if i in V:model.addConstr(out==1)
        else:model.addConstr(out<=1)
        model.addConstr(gp.quicksum(flow[j,i] for j,jj in A if jj==i)-gp.quicksum(flow[i,j] for ii,j in A if ii==i)==out)
    departures=gp.quicksum(x[o,j] for i,j in A if i==o)
    model.addConstr(departures==gp.quicksum(x[i,e] for i,j in A if j==e));model.addConstr(departures<=fleet)
    for i in V:model.addConstr(q[i]>=u[i]+h[i])
    events={};money=[]
    for i,j in A:
        if i in V and j in V:
            if b[i]+t[i,j]>a[j]+1e-10:model.addConstr(x[i,j]==0)
            model.addGenConstrIndicator(x[i,j],True,q[j]<=q[i]-u[i]-d[i,j])
        elif i in V and j in R:
            start=model.addVar(lb=0,ub=breaks[-1],name=f"charge_start[{i},{j}]")
            end=model.addVar(lb=0,ub=breaks[-1],name=f"charge_end[{i},{j}]")
            fs=model.addVar(lb=0,name=f"F_start[{i},{j}]");fe=model.addVar(lb=0,name=f"F_end[{i},{j}]")
            model.addGenConstrPWL(start,fs,breaks,cumulative);model.addGenConstrPWL(end,fe,breaks,cumulative)
            model.addConstr(start<=end)
            model.addGenConstrIndicator(x[i,j],False,start==0);model.addGenConstrIndicator(x[i,j],False,end==0)
            model.addGenConstrIndicator(x[i,j],True,start==b[i]+t[i,j])
            model.addGenConstrIndicator(x[i,j],True,end==start+(Q-q[j])/g)
            model.addGenConstrIndicator(x[i,j],True,q[j]<=q[i]-u[i]-d[i,j])
            for jj,k in A:
                if jj!=j:continue
                both=model.addVar(vtype=GRB.BINARY,name=f"charge_chain[{i},{j},{k}]")
                model.addConstr(both<=x[i,j]);model.addConstr(both<=x[j,k]);model.addConstr(both>=x[i,j]+x[j,k]-1)
                model.addGenConstrIndicator(both,True,end+t[j,k]<=a[k])
            events[i,j]=(start,end);money.append(fe-fs)
        elif i in (o,) or i in R:model.addGenConstrIndicator(x[i,j],True,q[j]<=Q-d[i,j])
        elif j==e:model.addGenConstrIndicator(x[i,j],True,q[i]-u[i]-d[i,j]>=0)
    model.setObjective(cf*departures+gp.quicksum(money),GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["arcs"]=[[i,j] for i,j in A if x[i,j].X>0.5]
        result["charging"]=[{"after":i,"copy":j,"start":s.X,"end":e.X,"cost":integral(e.X)-integral(s.X)} for (i,j),(s,e) in events.items() if x[i,j].X>0.5]
        obj=cf*sum(i==o for i,j in result["arcs"])+sum(ev["cost"] for ev in result["charging"])
        result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-4}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)
