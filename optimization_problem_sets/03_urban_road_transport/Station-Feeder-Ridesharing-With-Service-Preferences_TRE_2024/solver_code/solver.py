
import gurobipy as gp
from gurobipy import GRB
from solver_support import CHECKS, cli, number, unique, checked_optimize

def solve(data):
    if data.get("shared_pairing_layout")=="co-depot-three-seat-feeder-v1":
        from connected_feeder import feeder_pair_solve
        return feeder_pair_solve(data)
    if data.get("paired_routes"):
        from feeder_station import solve_feeder_station
        return solve_feeder_station(data)
    vehicles=data["vehicles"];K=unique(list(vehicles),"vehicles")
    requests=data["requests"];R=unique(list(requests),"requests")
    station=str(data["station"]);speed=number(data["speed"],"speed",0,strict=True)
    c=number(data["distance_cost"],"distance_cost",0);f=number(data["fixed_cost"],"fixed_cost",0)
    p={i:number(requests[i]["riders"],"riders",1,integer=True) for i in R}
    service={i:number(requests[i]["service_time"],"service_time",0) for i in R}
    latest={i:number(requests[i]["latest_station"],"latest_station",0) for i in R}
    T=max(latest.values());P=sum(p.values())
    origins={k:str(vehicles[k]["origin"]) for k in K}
    if station in R or any(o in R or o==station for o in origins.values()):raise ValueError("Station, requests and origins must be distinct")
    arcs={k:[(origins[k],j) for j in R]+[(i,j) for i in R for j in R+[station] if i!=j] for k in K}
    d={(i,j):number(data["distance"][i][j],"distance",0) for es in arcs.values() for i,j in es}
    model=gp.Model("P0081_complete_OP");model.Params.OutputFlag=0
    x={(k,i,j):model.addVar(vtype=GRB.BINARY,name=f"x[{k},{i},{j}]") for k in K for i,j in arcs[k]}
    y=model.addVars(K,vtype=GRB.BINARY,name="y")
    dt=model.addVars(K,lb=0,name="departure");t=model.addVars(K,R+[station],lb=0,name="arrival")
    rho=model.addVars(K,lb=0,vtype=GRB.INTEGER,name="riders")
    co=model.addVars(R,lb=0,vtype=GRB.INTEGER,name="excess_coriders")
    xi=model.addVars(R,lb=0,name="ride_time");z=model.addVars(R,lb=0,name="excess_ride")
    b={(k,i):gp.quicksum(x[k,i,j] for j in R+[station] if i!=j) for k in K for i in R}
    objective=gp.quicksum(c*d[i,j]*x[k,i,j] for k in K for i,j in arcs[k])+f*y.sum()
    for i in R:
        penalty=data["penalties"][requests[i]["group"]]
        objective+=p[i]*(number(penalty["ride"],"ride penalty",0)*z[i]+number(penalty["coriders"],"corider penalty",0)*co[i])
        model.addConstr(gp.quicksum(b[k,i] for k in K)==1,name=f"2[{i}]")
        for k in K:
            model.addConstr(gp.quicksum(x[k,j,i] for j in R+[origins[k]] if j!=i)==b[k,i],name=f"3[{k},{i}]")
            model.addConstr(co[i]>=rho[k]-p[i]-number(requests[i]["acceptable_coriders"],"acceptable_coriders",0,integer=True)-P*(1-b[k,i]),name=f"6[{k},{i}]")
            model.addConstr(t[k,i]>=number(requests[i]["earliest_pickup"],"earliest_pickup",0))
            model.addConstr(t[k,i]<=latest[i]-d[i,station]/speed-service[i],name=f"9[{k},{i}]")
            model.addConstr(t[k,station]<=latest[i]+T*(1-b[k,i]),name=f"10[{k},{i}]")
            model.addConstr(xi[i]>=t[k,station]-t[k,i]-T*(1-b[k,i]),name=f"12[{k},{i}]")
        model.addConstr(z[i]>=xi[i]-number(requests[i]["acceptable_ride"],"acceptable_ride",0),name=f"13[{i}]")
    for k in K:
        model.addConstr(y[k]==gp.quicksum(x[k,origins[k],j] for j in R),name=f"4a[{k}]")
        model.addConstr(y[k]==gp.quicksum(x[k,i,station] for i in R),name=f"4b[{k}]")
        model.addConstr(rho[k]==gp.quicksum(p[i]*b[k,i] for i in R),name=f"5a[{k}]")
        model.addConstr(rho[k]<=number(vehicles[k]["capacity"],"capacity",0,integer=True))
        model.addConstr(t[k,station]<=number(vehicles[k]["latest_station"],"vehicle latest",0),name=f"11[{k}]")
        model.addConstr(dt[k]>=number(vehicles[k]["ready_time"],"ready_time",0),name=f"14[{k}]")
        for i,j in arcs[k]:
            if i==origins[k]:model.addConstr(t[k,j]>=dt[k]+d[i,j]/speed-T*(1-x[k,i,j]),name=f"8[{k},{j}]")
            else:model.addConstr(t[k,j]>=t[k,i]+service[i]+d[i,j]/speed-T*(1-x[k,i,j]),name=f"7[{k},{i},{j}]")
    model.setObjective(objective,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        selected={k:[[i,j] for i,j in arcs[k] if x[k,i,j].X>0.5] for k in K}
        obj=sum(c*d[i,j] for pairs in selected.values() for i,j in pairs)+f*sum(y[k].X for k in K)
        for i in R:
            k=next(k for k in K if b[k,i].getValue()>0.5);pen=data["penalties"][requests[i]["group"]]
            obj+=p[i]*(pen["ride"]*max(0,t[k,station].X-t[k,i].X-requests[i]["acceptable_ride"])+pen["coriders"]*max(0,rho[k].X-p[i]-requests[i]["acceptable_coriders"]))
        result.update(arcs=selected,arrival_times={k:{i:t[k,i].X for i in R+[station]} for k in K})
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-4}
    if CHECKS and CHECKS[-1].get("has_incumbent"):
        result["validation"] = CHECKS[-1]["full_constraint_validation"]
        result["decision_values"] = CHECKS[-1]["primal_values"]
    return result

if __name__=="__main__":cli(solve)
