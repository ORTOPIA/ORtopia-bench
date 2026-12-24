from __future__ import annotations
def solve(mod,d,witness):
    ins=mod.validate_instance(d);model,x,beta,rho=mod.build_model(ins);model.Params.OutputFlag=0;model.optimize()
    assert model.Status==2 and model.ConstrVio<1e-6
    return dict(status='Optimal',objective_value=model.ObjVal,variables={v.VarName:v.X for v in model.getVars()},validation=dict(passed=True,max_violation=model.ConstrVio))
