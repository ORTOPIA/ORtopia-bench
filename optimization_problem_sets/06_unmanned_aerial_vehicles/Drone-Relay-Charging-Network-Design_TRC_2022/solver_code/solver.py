
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get("relay_chain"):
        from relay_network import solve_relay_network
        return solve_relay_network(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    S=unique(data["S"],"S");I=unique(data["I"],"I");N=unique(data["N"],"N")
    if set(S)&set(I):raise ValueError("Hubs and candidate stations must be disjoint")
    nodes=S+I;E=[tuple(map(str,e)) for e in data["E"]]
    if len(set(E))!=len(E):raise ValueError("Duplicate arcs")
    R=number(data["R"],"R",0,strict=True);theta=number(data["theta"],"theta",0)
    if theta>1:raise ValueError("theta must not exceed one")
    b1=number(data["beta1"],"beta1",0,strict=True);b2=number(data["beta2"],"beta2",0,strict=True)
    length={}
    for a,b in E:
        if a not in nodes or b not in I or a==b:raise ValueError("Arcs cannot enter hubs or be self loops")
        length[a,b]=number(data["length"][a][b],"length",0)
        if length[a,b]>2*R:raise ValueError("Arc longer than 2R")
    coverage={}
    for i in I:
        for n in N:
            v=number(data["coverage"][i][n],"coverage",0,integer=True)
            if v>1:raise ValueError("coverage must be binary")
            coverage[i,n]=v
    model=gp.Model("P0164_complete_relay_network");model.Params.OutputFlag=0
    x=model.addVars(I,vtype=GRB.BINARY,name="x")
    u=model.addVars(S,I,vtype=GRB.BINARY,name="u")
    y={(s,i,a,b):model.addVar(vtype=GRB.BINARY,name=f"y[{s},{i},{a},{b}]") for s in S for i in I for a,b in E}
    z={key:model.addVar(vtype=GRB.BINARY,name=f"z[{','.join(key)}]") for key in y}
    for s in S:
        for i in I:
            for k in nodes:
                out=gp.quicksum(y[s,i,a,b] for a,b in E if a==k)
                incoming=gp.quicksum(y[s,i,a,b] for a,b in E if b==k)
                rhs=u[s,i] if k==s else -u[s,i] if k==i else 0
                model.addConstr(out-incoming==rhs)
            model.addConstr(gp.quicksum(y[s,i,a,b] for a,b in E if a==s)<=1)
            for a,b in E:
                key=s,i,a,b
                model.addConstr(y[key]<=u[s,i])
                model.addConstr(y[key]<=x[b])
                model.addConstr(z[key]<=y[key]);model.addConstr(z[key]<=u[s,i])
                model.addConstr(z[key]>=y[key]+u[s,i]-1)
    for i in I:model.addConstr(gp.quicksum(u[s,i] for s in S)<=1)
    for n in N:model.addConstr(gp.quicksum(coverage[i,n]*u[s,i] for s in S for i in I)>=1)
    objective=(theta/b1)*gp.quicksum(length[a,b]*v for (s,i,a,b),v in z.items())+(1-theta)/b2*x.sum()
    model.setObjective(objective,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        selected=[i for i in I if x[i].X>0.5]
        paths=[{"hub":s,"terminal":i,"arcs":[[a,b] for a,b in E if y[s,i,a,b].X>0.5]} for s in S for i in I if u[s,i].X>0.5]
        obj=theta/b1*sum(length[a,b] for p in paths for a,b in p["arcs"])+(1-theta)/b2*len(selected)
        result.update(stations=selected,connections=paths)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
