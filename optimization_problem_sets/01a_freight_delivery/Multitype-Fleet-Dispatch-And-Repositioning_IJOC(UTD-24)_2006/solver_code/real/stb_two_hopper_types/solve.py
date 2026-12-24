"""Solve each independent first-observation subproblem; retain integer actions and LP prices."""
from pathlib import Path
import json, time
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
from native import compile_branch

home=Path(__file__).resolve().parent
J=json.loads((home/'instance.json').read_bytes())
def solve(b):
    keys,upper,c,terms,rhs,neq,na=compile_branch(J,b)
    rr=[];cc=[];vv=[]
    for i,column in enumerate(terms):
        for row,value in column:rr.append(row);cc.append(i);vv.append(value)
    M=csc_matrix((vv,(rr,cc)),shape=(len(rhs),len(keys)))
    rhs=np.array(rhs);upper=np.array(upper);c=np.array(c);start=time.monotonic()
    opt=linprog(-c,A_ub=M[neq:],b_ub=rhs[neq:],A_eq=M[:neq],b_eq=rhs[:neq],
                bounds=list(zip(np.zeros(len(c)),upper)),method='highs')
    assert opt.success,opt.message
    price=np.concatenate((-opt.eqlin.marginals,np.maximum(0,-opt.ineqlin.marginals)))
    denom=10**6
    prices=[int(round(denom*x)) for x in price]
    x=opt.x;fractional=max(abs(x[:na]-np.rint(x[:na])))
    if fractional>1e-7:
        lb=np.concatenate((rhs[:neq],np.full(len(rhs)-neq,-np.inf)))
        m=milp(-c,integrality=np.arange(len(keys))<na,bounds=Bounds(0,upper),
               constraints=LinearConstraint(M,lb,rhs),options={'time_limit':42,'mip_rel_gap':0})
        assert m.x is not None,m.message
        x=m.x
    assert max(abs(x[:na]-np.rint(x[:na])))<1e-6
    actions=[[*k,int(round(x[i]))] for i,k in enumerate(keys[:na]) if x[i]>.5]
    assert np.max(abs(M[:neq,:na]@np.rint(x[:na])-rhs[:neq]))<1e-6
    return dict(draw=b,actions=actions,dual_denominator=denom,dual_prices=prices,
                compressed_columns=len(keys),compressed_rows=len(rhs),lp_fractionality=float(fractional),
                branched_by_mip=bool(fractional>1e-7),elapsed=time.monotonic()-start)
res=[solve(b) for b in J['first_stage_draw_indices']]
(home/'solution.json').write_text(json.dumps(dict(first_stage=res,terminal_policy='Sort current positive demands by descending published credit, breaking ties by ascending market index. For each origin, allocate C114 cars before C214; stop each class at nonpositive net credit. Park remaining cars at their origin. Off-support week-one observations use the same feasible terminal greedy rule.'),separators=(',',':'))+'\n')
print([(z['draw'],z['lp_fractionality'],round(z['elapsed'],3)) for z in res])
