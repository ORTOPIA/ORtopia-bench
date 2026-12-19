
from solver_support import cli, checked_optimize
from model_impl import validate, Builder, status

def solve(data):
    if "paired_market" in data:
        from paired_market import solve_market
        return solve_market(data)
    s,bids,owner=validate(data)
    model,vs=Builder(data,s,bids,owner).build()
    checked_optimize(model,data)
    result={"status":status(model.Status),"objective_value":model.ObjVal if model.SolCount else None,
            "model_variant":"day_ahead_only",
            "scope":"Input V,W must describe the complete exact projection; this is not certified by dimensional checks"}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["all_variable_values"]={v.VarName:v.X for v in model.getVars()}
        values={name:{k:v.X for k,v in family.items()} for name,family in vs.items()}
        objective=sum(data["K_g"][g]*values["u"][g] for g in s["G_SLOW"])
        objective+=sum(data["P_i"][i]*data["Q_i"][i]*values["v"][i] for i in owner)
        objective+=sum(data["P_c"][c]*data["Q_c"][c]*values["x"][c] for c in s["C"])
        objective+=sum(data["P_r"][r]*data["Q_r"][r]*values["y"][r] for r in s["R"])
        result["variables"]=values
        result["verification"]={"independent_objective":objective,"objective_error":abs(objective-model.ObjVal),
                               "passed":abs(objective-model.ObjVal)<=1e-4}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)
