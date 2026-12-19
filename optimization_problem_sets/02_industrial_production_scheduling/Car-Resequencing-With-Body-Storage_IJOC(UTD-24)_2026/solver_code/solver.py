
import copy
from solver_support import cli, number, unique, CHECKS
from model_impl import solve as run_model

def solve(data):
    for key in ("B","M","J","L","W"):
        for value in unique(data["sets"][key],key):
            number(value,key,1,integer=True)
    for key in ("alpha","beta","gamma"):
        number(data[key],key,0,strict=True)
    for key in ("c_bar","q_bar"):number(data[key],key,1,integer=True)
    sets={key:set(map(str,values)) for key,values in data["sets"].items()}
    total=0
    demand_by_j={j:0 for j in sets["J"]}
    for key,value in data["d_bmj"].items():
        parts=[v.strip() for v in key.strip("()").split(",")]
        if len(parts)!=3 or any(v not in sets[s] for s,v in zip(("B","M","J"),parts)):
            raise ValueError("Unknown demand index")
        d=number(value,"d_bmj",0,integer=True)
        total+=d; demand_by_j[parts[2]]+=d
    if total<=0:raise ValueError("Total demand must be positive")
    for w in sets["W"]:
        expected=sum(demand_by_j[j]*number(data["r_j_w"][j][w],"r_j_w",0) for j in sets["J"])/total
        if abs(number(data["sigma_w"][w],"sigma_w",0)-expected)>1e-9:
            raise ValueError("sigma_w differs from the rate defined by demand")
    result=run_model(data)
    if result.get("objective_value") is not None:
        values=CHECKS[-1]["primal_values"]
        upstream={}
        for name,value in values.items():
            if name.startswith("x[") and value>0.5:
                i,b,m,j=map(int,name[2:-1].split(","))
                upstream[i]=(str(b),str(m),str(j))
        out=[upstream[v["upstream_car"]] for v in result["downstream_sequence"]]
        bc=sum(upstream[i][0]!=upstream[i+1][0] for i in range(1,total))
        cc=sum(upstream[i][1]!=upstream[i+1][1] for i in range(1,total))
        deviation=0
        for w in sets["W"]:
            cumulative=0
            for p,(_,_,j) in enumerate(out,1):
                cumulative+=data["r_j_w"][j][w]
                deviation+=abs(cumulative-p*data["sigma_w"][w])
        objective=data["alpha"]*bc+data["beta"]*cc+data["gamma"]*deviation
        result["upstream_sequence"]=upstream
        result["verification"]={"independent_objective":objective,
            "objective_error":abs(objective-result["objective_value"]),
            "passed":abs(objective-result["objective_value"])<=1e-4}
    result["validation"] = CHECKS[-1]["full_constraint_validation"]
    result["decision_values"] = CHECKS[-1].get("primal_values", {})
    return result

if __name__=="__main__":cli(solve)
