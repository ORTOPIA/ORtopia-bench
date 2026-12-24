from __future__ import annotations
def solve(mod,d,witness):
    m,x,y,eta,gamma=mod.build_model(d);m.Params.OutputFlag=0;m.Params.MIPGap=0;m.optimize();assert m.Status==2
    m._N=d['N']
    sol=mod.collect_solution(m,x,y,eta,gamma);assert m.ConstrVio<1e-6 and m.IntVio<1e-6
    return dict(status='Optimal',objective_value=m.ObjVal,solution=sol,best_bound=m.ObjBound,validation=dict(passed=True,max_violation=m.ConstrVio))
