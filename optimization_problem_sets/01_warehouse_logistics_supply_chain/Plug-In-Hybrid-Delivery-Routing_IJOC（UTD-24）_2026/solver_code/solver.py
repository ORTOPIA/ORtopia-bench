"""Complete source RouteOptimization VRPTW, 3600seconds per instance."""
import argparse,json,math
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
def solve(d):
    if d.get('complete_arc_encoding',{}).get('schema')=='euclidean_delivery_speed_v1':
        from hybrid_fleet import solve as solve_complete
        return solve_complete(d)
    N=d["customers"];o=d["start_depot"];e=d["end_depot"];V=[o]+N+[e]
    arcs=[tuple(a) for a in d["arcs"]];Q=float(d["vehicle_capacity"]);K=int(d["fleet_limit"]);demand=d["demand"]
    if Q<=0 or K<1 or len(set(V))!=len(V):raise ValueError("Invalid capacity, fleet or node identifiers")
    if any(not 0<demand[i]<=Q for i in N):raise ValueError("Each customer demand must be positive and fit a vehicle")
    if len(set(arcs))!=len(arcs) or any(i not in V or j not in V or i==j or j==o or i==e for i,j in arcs):raise ValueError("Invalid arc")
    if len(d["arc_energy"])!=len(arcs) or len(d["distance"])!=len(arcs) or len(d["speed"])!=len(arcs):raise ValueError("Arc dimensions")
    m=gp.Model("source_complete_fixed_speed_route");m.Params.TimeLimit=3600;m.Params.Threads=2;m.Params.MIPGap=1e-4
    x=m.addVars(arcs,vtype=GRB.BINARY,name="x");t=m.addVars(V,lb=-GRB.INFINITY,name="t");w=m.addVars([o]+N,lb=0,name="w")
    depart=gp.quicksum(x[a] for a in arcs if a[0]==o)
    m.addConstr(depart<=K,name="fleet_upper");m.addConstr(depart>=math.ceil(sum(demand[i] for i in N)/Q),name="fleet_lower")
    for i in N:
        outgoing=gp.quicksum(x[a] for a in arcs if a[0]==i)
        incoming=gp.quicksum(x[a] for a in arcs if a[1]==i)
        m.addConstr(outgoing==1,name="customer_once_"+i);m.addConstr(outgoing==incoming,name="flow_"+i)
    for i in V:
        m.addConstr(t[i]>=d["time_lower"][i],name="earliest_"+i);m.addConstr(t[i]<=d["time_upper"][i],name="latest_"+i)
    for k,(i,j) in enumerate(arcs):
        travel=d["distance"][k]/d["speed"][k]
        m.addConstr(t[i]+w[i]+travel-t[j]<=d["time_M"][k]*(1-x[i,j]),name="time_"+str(k))
    for mask in range(1,1<<len(N)):
        S={N[k] for k in range(len(N)) if mask&(1<<k)}
        m.addConstr(gp.quicksum(x[i,j] for i,j in arcs if i in S and j not in S)>=math.ceil(sum(demand[i] for i in S)/Q),name="capacity_cut_"+str(mask))
    m.setObjective(gp.quicksum(d["arc_energy"][k]*x[a] for k,a in enumerate(arcs)),GRB.MINIMIZE)
    checked_optimize(m)
    result={"status":int(m.Status),"objective_value":m.ObjVal if m.SolCount else None,"time_limit_seconds":3600}
    if m.SolCount:
        result["validation"]=m._full_constraint_validation
        selected=[a for a in arcs if x[a].X>.5];routes=[];seen=set()
        for a in selected:
            if a[0]!=o:continue
            route=[o,a[1]]
            while route[-1]!=e:
                if route[-1] in seen:raise RuntimeError("Duplicate/cyclic customer")
                seen.add(route[-1]);successor=[v for u,v in selected if u==route[-1]]
                if len(successor)!=1:raise RuntimeError("Invalid route degree")
                route.append(successor[0])
            routes.append(route)
        loads=[sum(demand[i] for i in r[1:-1]) for r in routes]
        result.update(routes=routes,route_loads=loads,route_check={"passed":seen==set(N) and all(load<=Q+1e-6 for load in loads) and len(routes)<=K},
                      variables={v.VarName:v.X for v in m.getVars()},mip_gap=m.MIPGap)
        if not result["route_check"]["passed"]:raise ValueError("Route coverage/capacity/fleet check failed")
    return result
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--instance",required=True);p.add_argument("--output",required=True);a=p.parse_args()
    result=solve(json.loads(Path(a.instance).read_text(encoding="utf-8-sig")));Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2),encoding="utf-8")
