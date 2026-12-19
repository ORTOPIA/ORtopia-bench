"""Current complete P0072 model: original 24 families plus global drone ownership.
The additional inequality corrects physical identity reuse across trucks.
See adjacent 02_mathematical_model.tex and phase2_change_record.json.
"""
import json
import sys
import gurobipy as gp
from gurobipy import GRB

# Load the problem-specific TeX checker without depending on the caller's sys.path.
from pathlib import Path as _CheckerPath
import importlib.util as _checker_import
_checker_spec=_checker_import.spec_from_file_location(__name__+'_tex_checker',_CheckerPath(__file__).with_name('model_constraints.py'))
_checker=_checker_import.module_from_spec(_checker_spec)
_checker_spec.loader.exec_module(_checker)


def solve(data,time_limit=3600,warm_start=None):
    d = dict(data)
    d.update(data.get("sets", {}))
    d.update(data.get("parameters", {}))
    required = "V Z Z_d K_v K_d A t_v t_d s_v s_d t_0 q q_d Q Gamma E_ij l M M_prime M_j M_prime_j M_ij M_prime_ij M_ijl M_doubleprime_ij".split()
    missing = [key for key in required if key not in d]
    if missing:
        raise ValueError("Missing fixed-model inputs: " + ", ".join(missing) + "; coordinates and a scalar range threshold do not specify all model matrices/big-M constants")
    V,Z,Zd,Kv,Kd = [list(d[k]) for k in ["V","Z","Z_d","K_v","K_d"]]
    A = [tuple(a) for a in d["A"]]
    if 0 not in V or not set(Zd)<=set(Z)<=set(V):
        raise ValueError("Expected one depot 0 in V and Z_d subset Z subset V")
    def par(name,*idx):
        value=d[name]
        if not isinstance(value,dict):
            return float(value)
        flat=",".join(map(str,idx))
        if flat in value:return float(value[flat])
        for key in idx:
            value=value[key] if key in value else value[str(key)]
        return float(value)
    m=gp.Model("P0072_global_drone_ownership")
    m.Params.Threads=2
    m.Params.TimeLimit=3600
    x=m.addVars([(k,i,j) for k in Kv for i,j in A],vtype=GRB.BINARY,name="x")
    y=m.addVars(Kv,Kd,vtype=GRB.BINARY,name="y")
    h=m.addVars(Kv,Z,vtype=GRB.BINARY,name="h")
    u=m.addVars(Z,Zd,vtype=GRB.BINARY,name="u")
    z=m.addVars(Z,Zd,vtype=GRB.BINARY,name="z")
    w=m.addVars(Kv,Z,lb=0,name="omega")
    arrival=m.addVars(V,lb=0,name="a")
    phi=m.addVars(Z,lb=0,name="phi")
    X=lambda k,i,j:x.get((k,i,j),0)
    U=lambda i,j:u.get((i,j),0)
    HS=lambda i:gp.quicksum(h[k,i] for k in Kv)
    YS=lambda k:gp.quicksum(y[k,e] for e in Kd)
    IN=lambda k,j:gp.quicksum(X(k,i,j) for i in V)
    m.setObjective(gp.quicksum(par("t_v",i,j)*x[k,i,j] for k in Kv for i,j in A)+phi.sum(),GRB.MINIMIZE)
    for j in Z:
        m.addConstr(gp.quicksum(IN(k,j) for k in Kv)+gp.quicksum(U(i,j) for i in Z)==1,name=f"line33_{j}")
    for k in Kv:
        m.addConstr(gp.quicksum(X(k,0,j) for j in Z)<=1,name=f"line34_{k}")
        for j in V:
            m.addConstr(IN(k,j)==gp.quicksum(X(k,j,i) for i in V),name=f"line35_{k}_{j}")
        m.addConstr(YS(k)<=par("Gamma"),name=f"line39_{k}")
        for i in Z:
            m.addConstr(h[k,i]<=YS(k),name=f"line37_{k}_{i}")
            m.addConstr(h[k,i]<=IN(k,i),name=f"line38_{k}_{i}")
            m.addConstr(gp.quicksum(z[i,j] for j in Zd)<=YS(k)+par("M")*(1-h[k,i]),name=f"line46_{k}_{i}")
            m.addConstr(par("q",i)+gp.quicksum(par("q",j)*U(i,j) for j in Zd)-w[k,i]<=par("M_j",i)*(1-IN(k,i)),name=f"line48_{k}_{i}")
        m.addConstr(gp.quicksum(w[k,j] for j in Z)+par("q_d")*YS(k)<=par("Q"),name=f"line49_{k}")
    for drone in Kd:
        m.addConstr(gp.quicksum(y[k,drone] for k in Kv)<=1,name=f"global_drone_owner_{drone}")
    for i in Z:
        m.addConstr(gp.quicksum(z[i,j] for j in Zd)<=1+par("M_prime")*HS(i),name=f"line47_{i}")
        m.addConstr(par("t_v",0,i)-arrival[i]<=par("M_prime_j",i)*(1-gp.quicksum(X(k,0,i) for k in Kv)),name=f"line50_{i}")
        m.addConstr(phi[i]>=par("s_v",i)*gp.quicksum(IN(k,i) for k in Kv),name=f"line54_{i}")
        for j in V:
            m.addConstr(arrival[i]+phi[i]+par("t_v",i,j)-arrival[j]<=par("M_ij",i,j)*(1-gp.quicksum(X(k,i,j) for k in Kv)),name=f"line51_{i}_{j}")
        for j in Zd:
            m.addConstr(u[i,j]<=HS(i),name=f"line36_{i}_{j}")
            m.addConstr(u[i,j]<=par("E_ij",i,j),name=f"line40_{i}_{j}")
            if i not in Zd:m.addConstr(z[i,j]<=u[i,j],name=f"line43_{i}_{j}")
            m.addConstr(arrival[i]+par("t_0")+par("t_d",i,j)-arrival[j]<=par("M_prime_ij",i,j)*(2-z[i,j]-u[i,j]),name=f"line52_{i}_{j}")
            m.addConstr(arrival[j]+par("s_d",j)+par("t_d",j,i)-arrival[i]-phi[i]<=par("M_doubleprime_ij",i,j)*(1-u[i,j]),name=f"line55_{i}_{j}")
    for j in Zd:
        m.addConstr(gp.quicksum(u[i,j] for i in Z)==gp.quicksum(z[i,j] for i in Z),name=f"line41_{j}")
        for i in Zd:
            m.addConstr(z[i,j]+HS(i)<=1+u[i,j],name=f"line42_{i}_{j}")
            m.addConstr(z[i,j]<=gp.quicksum(u[l,i] for l in Z)+HS(i),name=f"line45_{i}_{j}")
            for l in Z:
                m.addConstr(u[l,i]-u[l,j]<=1+HS(i)-z[i,j],name=f"line44_{l}_{i}_{j}")
                m.addConstr(arrival[i]+par("s_d",i)+par("t_d",i,l)+par("t_0")+par("t_d",l,j)-arrival[j]<=par("M_ijl",i,j,l)*(2-z[i,j]-u[l,i]),name=f"line53_{l}_{i}_{j}")
    for i in V:m.addConstr(arrival[i]<=par("l",i),name=f"line56_{i}")
    # All-truck partial start, respecting original demands and number of trucks.
    paths={k:[0] for k in Kv};loads={k:0 for k in Kv}
    for j in sorted(Z,key=lambda j:-par('q',j)):
        opts=[k for k in Kv if loads[k]+par('q',j)<=par('Q')]
        if not opts:break
        k=min(opts,key=lambda k:loads[k]);paths[k].append(j);loads[k]+=par('q',j)
    if sum(len(v)-1 for v in paths.values())==len(Z):
        for k in Kv:
            route=paths[k]+[0];arcs=set(zip(route,route[1:]))
            for i,j in A:x[k,i,j].Start=int((i,j) in arcs)
        for var in list(y.values())+list(h.values())+list(u.values())+list(z.values()):var.Start=0
    m.Params.FeasibilityTol=1e-8
    m.Params.IntFeasTol=1e-8
    m.update()
    if warm_start:
        for var in m.getVars():
            if var.VarName in warm_start:
                var.Start = float(warm_start[var.VarName])
    m.optimize()
    status={2:"optimal",3:"infeasible",4:"inf_or_unbd",5:"unbounded",9:"time_limit"}.get(m.Status,str(m.Status))
    result={"status":status,"objective":m.ObjVal if m.SolCount else None,"solver_status_code":m.Status}
    result.update({"time_limit":m.Params.TimeLimit,"runtime":m.Runtime,"solution_count":m.SolCount})
    if m.SolCount:
        result["decision_values"]={v.VarName:v.X for v in m.getVars()}
        result["objective_bound"]=m.ObjBound
        result["relative_gap"]=m.MIPGap
        result['validation']=_checker.check_solution(data,result['decision_values'],m.ObjVal)
        if not result['validation']['passed']:result['status']='validation_failed' 
    result["_model"]=m
    return result

if __name__=="__main__":
    with open(sys.argv[1],encoding="utf-8-sig") as f:payload=json.load(f)
    try:result=solve(payload)
    except (ValueError,KeyError) as exc:result={"status":"missing_input","objective":None,"error":str(exc)}
    result.pop("_model",None)
    print(json.dumps(result,ensure_ascii=False,indent=2))
