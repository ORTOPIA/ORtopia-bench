from __future__ import annotations
def solve(mod,d,witness):
    p=mod.validate_instance(d);m,v,th=mod.build_model(p);m.Params.OutputFlag=0;m.optimize()
    assert m.Status==2 and m.ConstrVio<1e-6 and m.IntVio<1e-6
    return dict(status='Optimal',objective_value=m.ObjVal,best_bound=m.ObjBound,variables={x.VarName:x.X for x in m.getVars()},validation=dict(passed=True,max_violation=m.ConstrVio))
