
from solver_support import cli, number, unique, CHECKS
from model_impl import solve_instance

def solve(data):
    if "scenario_samples" in data:
        from cloud_deployment import solve_cloud
        return solve_cloud(data,data.get("time_limit_seconds",3600))
    sets=data["sets"]
    for key in ("D1","L","S","T","T1","T2","P","Omega"):
        unique(sets[key],key,nonempty=key not in ("D1","T1","T2"))
    if set(sets["T1"])&set(sets["T2"]) or list(sets["T1"])+list(sets["T2"])!=list(sets["T"]):
        raise ValueError("T1 and T2 must partition ordered T")
    risk=data["risk_measure"]
    if risk.get("type")!="cvar":raise ValueError("Selected core model requires cvar")
    alpha=number(risk["alpha"],"confidence alpha",0)
    if alpha>=1:raise ValueError("alpha must be smaller than 1")
    def nonnegative_tree(value,label,integer=False):
        if isinstance(value,dict):
            for k,v in value.items():nonnegative_tree(v,label+"."+k,integer)
        else:number(value,label,0,integer=integer)
    for key in ("c_d_t","u_d","h_d_s","b_l"):
        nonnegative_tree(data["parameters"][key],key)
    for key in ("capacity_l","rho_1_l","sigma_1_s","delta_1_p_t"):
        nonnegative_tree(data["parameters"][key],key,True)
    for omega in sets["Omega"]:
        for key in ("c_d_t","u_d","h_d_s"):nonnegative_tree(data["scenarios"][omega][key],key)
    result=solve_instance(data)
    result["objective_value"]=result.get("objective")
    if result.get("message"):result["error"]=result["message"]
    if result["objective_value"] is not None:
        first=result["first_stage"]
        def cost(parameters,demands,assignments,suppliers):
            placed={d:0 for d in demands};value=0
            for key,x in assignments.items():
                d,l,t=key.split("|")
                value+=parameters["c_d_t"][d][t]*x;placed[d]+=x
            value+=sum(parameters["u_d"][d]*(1-placed[d]) for d in demands)
            for key,x in suppliers.items():
                d,s=key.split("|");value+=parameters["h_d_s"][d][s]*x
            return value
        base=cost(data["parameters"],sets["D1"],first["stage1_assignments"],first["stage1_suppliers"])
        base+=sum(data["parameters"]["b_l"][l]*x for l,x in first["row_building"].items())
        costs=[]
        for omega in sets["Omega"]:
            second=result["second_stage"][omega];p=data["scenarios"][omega]
            costs.append(cost(p,p["D2"],second["assignments"],second["suppliers"]))
        cvar=min(eta+sum(max(q-eta,0) for q in costs)/((1-alpha)*len(costs)) for eta in costs)
        objective=base+cvar
        error=abs(objective-result["objective_value"])
        result["verification"]={"independent_stage1_cost":base,"independent_scenario_costs":costs,
            "independent_cvar":cvar,"independent_objective":objective,"objective_error":error,"passed":error<=1e-4}
    result["validation"] = CHECKS[-1]["full_constraint_validation"] if CHECKS else {"passed":False,"reason":"no_validated_incumbent"}
    result["decision_values"] = CHECKS[-1].get("primal_values",{}) if CHECKS else {}
    return result

if __name__=="__main__":cli(solve)
