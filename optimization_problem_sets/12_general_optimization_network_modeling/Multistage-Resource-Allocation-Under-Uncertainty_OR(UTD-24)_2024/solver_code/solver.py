
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get('scenario_tree',{}).get('encoding')=='full_binary_pcg64_shared_resources':
        from resource_tree import solve_tree
        return solve_tree(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    if data.get("model_variant","baseline") not in ("baseline","deterministic_equivalent"):
        raise ValueError("This solver returns the core policy, not a LDDR bound")
    stages=data["stages"];order=unique([s["id"] for s in stages],"stages")
    spec={str(s["id"]):s["variables"] for s in stages}
    for stage,variables in spec.items():unique([v["name"] for v in variables],"variable names")
    raw=data["scenario_tree"]["nodes"]
    ids=unique([n["id"] for n in raw],"node ids")
    nodes={str(n["id"]):n for n in raw}
    children={i:[] for i in ids};roots=[]
    for i,n in nodes.items():
        if str(n["stage"]) not in order:raise ValueError("Unknown stage")
        n["probability"]=number(n["probability"],"unconditional probability",0,strict=True)
        parent=n.get("parent")
        if parent is None:roots.append(i)
        else:
            parent=str(parent)
            if parent not in nodes:raise ValueError("Unknown parent")
            if order.index(str(n["stage"]))!=order.index(str(nodes[parent]["stage"]))+1:
                raise ValueError("Every edge must connect consecutive stages")
            children[parent].append(i)
    if len(roots)!=1 or str(nodes[roots[0]]["stage"])!=order[0] or abs(nodes[roots[0]]["probability"]-1)>1e-9:
        raise ValueError("One deterministic root of probability one is required")
    for i,n in nodes.items():
        if children[i]:
            if abs(sum(nodes[j]["probability"] for j in children[i])-n["probability"])>1e-9:
                raise ValueError("Children probabilities must sum to parent probability")
        elif str(n["stage"])!=order[-1]:raise ValueError("Leaf before final stage")
    model=gp.Model("P0082_original_MSMIP")
    model.Params.OutputFlag=0
    x={}
    for i,n in nodes.items():
        st=spec[str(n["stage"])];bounds=n.get("bounds",{})
        for k,v in enumerate(st):
            lb=bounds.get("lb",[v2.get("lb") for v2 in st])[k]
            ub=bounds.get("ub",[v2.get("ub") for v2 in st])[k]
            typ=str(n.get("types",[v2.get("vtype","C") for v2 in st])[k]).upper()
            types={"B":GRB.BINARY,"BINARY":GRB.BINARY,"I":GRB.INTEGER,"INTEGER":GRB.INTEGER,"C":GRB.CONTINUOUS,"CONTINUOUS":GRB.CONTINUOUS}
            if typ not in types:raise ValueError("Unknown variable type")
            lo=-GRB.INFINITY if lb is None else number(lb,"lb")
            hi=GRB.INFINITY if ub is None else number(ub,"ub")
            x[i,k]=model.addVar(lb=lo,ub=hi,vtype=types[typ],name=f"x[{i},{v['name']}]")
    def vector(raw,size,label):
        if len(raw)!=size:raise ValueError(label+" has wrong dimension")
        return [number(v,label) for v in raw]
    objective=gp.LinExpr()
    obj_coeff={}
    for i,n in nodes.items():
        size=len(spec[str(n["stage"])])
        c=vector(n.get("objective",n.get("c",[])),size,"c")
        obj_coeff[i]=c
        objective+=n["probability"]*gp.quicksum(c[k]*x[i,k] for k in range(size))
        a=n.get("A",[]);b=n.get("b",[])
        if len(a)!=len(b):raise ValueError("A,b row mismatch")
        for r,(row,rhs) in enumerate(zip(a,b)):
            av=vector(row,size,"A")
            expr=gp.quicksum(av[k]*x[i,k] for k in range(size))
            if n.get("parent") is not None:
                parent=str(n["parent"]);psize=len(spec[str(nodes[parent]["stage"])])
                bv=vector(n["B"][r],psize,"B")
                expr+=gp.quicksum(bv[k]*x[parent,k] for k in range(psize))
            model.addConstr(expr==number(rhs,"b"),name=f"state[{i},{r}]")
        rows=data.get("stage_constraint_sets",{}).get(str(n["stage"]),[])+n.get("local_constraints",n.get("X_constraints",[]))
        for r,row in enumerate(rows):
            cv=vector(row["coefficients"],size,"local coefficients")
            expr=gp.quicksum(cv[k]*x[i,k] for k in range(size))
            rhs=number(row["rhs"],"local rhs");sense=row["sense"]
            if sense=="<=":con=expr<=rhs
            elif sense==">=":con=expr>=rhs
            elif sense=="=":con=expr==rhs
            else:raise ValueError("Unknown constraint sense")
            model.addConstr(con,name=f"local[{i},{r}]")
    model.setObjective(objective,GRB.MINIMIZE)
    checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",5:"Unbounded",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None,
            "model_variant":"original_MSMIP_scenario_tree",
            "scope":"Exact for the input finite distribution; a sampled tree is only that sampled distribution"}
    if model.SolCount:
        result["policy"]={i:{v["name"]:x[i,k].X for k,v in enumerate(spec[str(n["stage"])])} for i,n in nodes.items()}
        rec=sum(n["probability"]*sum(obj_coeff[i][k]*result["policy"][i][v["name"]]
            for k,v in enumerate(spec[str(n["stage"])])) for i,n in nodes.items())
        result["verification"]={"independent_objective":rec,"objective_error":abs(rec-model.ObjVal),
            "passed":abs(rec-model.ObjVal)<=1e-5,"nonanticipativity":"one decision per history node"}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
