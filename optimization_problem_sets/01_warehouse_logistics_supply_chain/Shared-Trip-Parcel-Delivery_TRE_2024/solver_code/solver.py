
import itertools
import time
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data,time_limit=3600):
    if data.get('route_generation')=='single_depot_customer_cycle_v2':
        from parcel_cycle import parcel_cycle_solve
        return parcel_cycle_solve(data,time_limit)
    if data.get('route_generation')=='paired_pickup_zones_v1':
        from parcel_route_master import solve
        return solve(data,time_limit)
    orders=data["orders"];P=unique(list(orders),"orders")
    shared=data["shared"];dedicated=data["dedicated"]
    if set(shared)&set(dedicated):raise ValueError("Vehicle identifiers must be distinct")
    depot=str(data["depot"]);end_depot=str(data.get("depot_end",depot))
    ed=number(data["detour_compensation"],"detour_compensation",0);eo=number(data["order_compensation"],"order_compensation",0)
    deadline=time.monotonic()+min(3600.,number(time_limit,"time_limit",0,strict=True))
    allroutes={};capacities={}
    for vid,v in {**shared,**dedicated}.items():
        capacity=number(v["capacity"],"capacity",0,integer=True);capacities[vid]=capacity
        is_shared=vid in shared;end=str(v["destination"]) if is_shared else end_depot
        routes=[{"orders":[],"cost":0,"base_route_cost":v["direct_cost"]}] if is_shared else []
        for size in range(1,min(capacity,len(P))+1):
            for seq in itertools.permutations(P,size):
                if time.monotonic()>deadline:raise ValueError("Complete route enumeration timed out")
                t=max([number(v["earliest_depot"],"earliest_depot",0) if is_shared else 0]+[number(orders[p]["ready"],"ready",0) for p in seq])
                departure=t;previous=depot;cost=number(v["to_depot_cost"],"to_depot_cost") if is_shared else 0
                valid=True;arrivals=[]
                for p in seq:
                    node=str(orders[p]["node"])
                    if previous!=node:
                        t+=number(data["travel_time"][previous][node],"travel_time",0)
                        cost+=number(v["arc_cost"][previous][node],"arc_cost")
                    if t>number(orders[p]["deadline"],"deadline",0):valid=False;break
                    arrivals.append(t);previous=node
                if not valid:continue
                if previous!=end:
                    t+=number(data["travel_time"][previous][end],"travel_time",0)
                    cost+=number(v["arc_cost"][previous][end],"arc_cost")
                limit=number(v["latest_arrival"] if is_shared else data["dedicated_deadline"],"latest_arrival",0)
                if t>limit:continue
                objective=ed*(cost-number(v["direct_cost"],"direct_cost"))+eo*size if is_shared else cost+number(v["fixed_cost"],"fixed_cost")
                routes.append({"orders":seq,"cost":objective,"base_route_cost":cost,"departure":departure,"arrivals":arrivals,"finish":t})
        allroutes[vid]=routes
    model=gp.Model("P0193_full_route_formulation");model.Params.OutputFlag=0
    x={(v,j):model.addVar(vtype=GRB.BINARY,name=f"route[{v},{j}]") for v,rs in allroutes.items() for j in range(len(rs))}
    for p in P:model.addConstr(gp.quicksum(x[v,j] for v,rs in allroutes.items() for j,r in enumerate(rs) if p in r["orders"])==1,name=f"21[{p}]")
    for v,rs in allroutes.items():
        expr=gp.quicksum(x[v,j] for j in range(len(rs)))
        model.addConstr(expr==1 if v in shared else expr<=1,name=f"vehicle[{v}]")
        model.addConstr(gp.quicksum(len(r["orders"])*x[v,j] for j,r in enumerate(rs))<=capacities[v])
    model.setObjective(gp.quicksum(r["cost"]*x[v,j] for v,rs in allroutes.items() for j,r in enumerate(rs)),GRB.MINIMIZE)
    checked_optimize(model,data,deadline=deadline)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"complete_route_counts":{v:len(r) for v,r in allroutes.items()}}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["routes"]={v:[r for j,r in enumerate(rs) if x[v,j].X>0.5] for v,rs in allroutes.items()}
        obj=sum(r["cost"] for rs in result["routes"].values() for r in rs)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)
