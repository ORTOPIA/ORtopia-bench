
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get('locker_profile')=='paired_mandatory_pickups':
        import importlib.util
        from pathlib import Path
        entry=Path(__file__).resolve().parents[1]/'generator.py'
        spec=importlib.util.spec_from_file_location('locker_native_generator',entry)
        generator=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        generator._begin_case_budget(float(data.get('time_limit_seconds',3600)))
        solver=generator._load_component('solver_code/solver.py','locker_native_solver')
        return solver.solve(data)

    L=unique(data["lockers"],"lockers",False);D=unique(data["delivery_customers"],"delivery_customers")
    K=unique(data["pickup_customers"],"pickup_customers",False);o=str(data["depot"])
    if len(set(L+D+K+[o]))!=len(L+D+K+[o]):raise ValueError("Node identifiers must be disjoint")
    q={c:number(data["demand"][c],"demand",0,strict=True) for c in D+K}
    S={k:unique(data["willing"][k],"willing",False) for k in K}
    for k in K:
        if not set(S[k])<=set(D) or str(data["pickup_at"][k]) not in L+[o]:raise ValueError("Invalid OC customer or pickup point")
    model=gp.Model("P0331_complete_two_echelon");model.Params.OutputFlag=0
    z=model.addVars(D,vtype=GRB.BINARY,name="zPF")
    zl=model.addVars(L,D,vtype=GRB.BINARY,name="zLF")
    zs=model.addVars(L,vtype=GRB.BINARY,name="zSUP")
    w={(c,k):model.addVar(vtype=GRB.BINARY,name=f"w[{c},{k}]") for k in K for c in S[k]}
    dl={l:gp.quicksum(q[k]+gp.quicksum(q[c]*w[c,k] for c in S[k]) for k in K if str(data["pickup_at"][k])==l)+gp.quicksum(q[c]*zl[l,c] for c in D) for l in L}
    for c in D:model.addConstr(z[c]+gp.quicksum(zl[l,c] for l in L)+gp.quicksum(w[c,k] for k in K if c in S[k])==1)
    for k in K:model.addConstr(gp.quicksum(w[c,k] for c in S[k])<=1)
    for l in L:model.addConstr(dl[l]<=number(data["locker_capacity"][l],"locker_capacity",0)*zs[l])
    routes={};costs=[]
    fleets=[("PF",o,D,z,{c:q[c]*z[c] for c in D}),("SUP",o,L,zs,dl)]
    fleets += [("LF:"+l,l,D,{c:zl[l,c] for c in D},{c:q[c]*zl[l,c] for c in D}) for l in L]
    for label,base,J,visit,demand in fleets:
        f=data["fleets"][label];cap=number(f["capacity"],"capacity",0,strict=True)
        nodes=[base]+J;A=[(i,j) for i in nodes for j in nodes if i!=j]
        x=model.addVars(A,vtype=GRB.BINARY,name="x"+label)
        y=model.addVars(A,lb=0,name="y"+label)
        for i in J:
            model.addConstr(gp.quicksum(x[i,j] for j in nodes if j!=i)==visit[i])
            model.addConstr(gp.quicksum(x[j,i] for j in nodes if j!=i)==visit[i])
            model.addConstr(gp.quicksum(y[j,i]-y[i,j] for j in nodes if j!=i)==demand[i])
            model.addConstr(y[i,base]==0)
        model.addConstr(gp.quicksum(x[base,j]-x[j,base] for j in J)==0)
        model.addConstr(gp.quicksum(y[j,base]-y[base,j] for j in J)==-gp.quicksum(demand.values()))
        for i,j in A:
            model.addConstr(y[i,j]<=cap*x[i,j])
            costs.append((number(f["cost"][i][j],"arc cost",0),x[i,j]))
        routes[label]=(x,y)
    costs += [(number(data["compensation"][k][c],"compensation",0),v) for (c,k),v in w.items()]
    model.setObjective(gp.quicksum(c*v for c,v in costs),GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["fleet_arcs"]={a:[{"from":i,"to":j,"load":y[i,j].X} for (i,j),v in x.items() if v.X>0.5] for a,(x,y) in routes.items()}
        result["oc_assignments"]=[[c,k] for (c,k),v in w.items() if v.X>0.5]
        obj=sum(c*v.X for c,v in costs)
        result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-5}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)
