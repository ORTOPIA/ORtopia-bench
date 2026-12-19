"""Literal robust counterpart (31a), (28g,h), (31c,d) in fixed 02 model.
Matrix order: HK=(h,k), P=(h,k,r), using supplied set order.
D: nHK x uncertainty_dimension; A: nP x nHK; S: nH x nHK.
No covariance matrix, reference flow or reference objective is inferred.
"""
import json
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


def solve(data, time_limit=3600):
    if data.get('encoding')=='diagonal_shared_demand_ball':
        from transit_share_model import solve_shares
        return solve_shares(data)
    sets, par = data['sets'], data['parameters']
    missing=[k for k in ('D','A','S','f_tilde_hkr','Z_f_tilde') if k not in par]
    if missing:
        raise ValueError('Fixed model (31a)/(28g) requires explicit parameters: '+', '.join(missing))
    H,K,R=sets['H'],sets['K'],sets['R_k']
    HK=[(h,k) for h in H for k in K]
    P=[(h,k,r) for h,k in HK for r in R[k]]
    n,t=len(HK),len(H)
    D,AA,S=par['D'],par['A'],par['S']
    q=len(D[0])
    if len(D)!=n or any(len(row)!=q for row in D): raise ValueError('D shape must be nHK x q')
    if len(AA)!=len(P) or any(len(row)!=n for row in AA): raise ValueError('A shape must be nP x nHK')
    if len(S)!=t or any(len(row)!=n for row in S): raise ValueError('S shape must be nH x nHK')
    d=[float(par['d_bar_hk'][h][k]) for h,k in HK]
    beta=[float(par['beta_hkr'][h][k][r]) for h,k,r in P]
    ref=[float(par['f_tilde_hkr'][h][k][r]) for h,k,r in P]
    unc=par['uncertainty_set_parameters']
    rho=float(unc['rho']); Gamma=float(unc['Gamma'])
    dL=[unc['demand_bounds']['lower_factor']*x for x in d]
    dU=[unc['demand_bounds']['upper_factor']*x for x in d]
    sd=[sum(S[i][j]*d[j] for j in range(n)) for i in range(t)]
    hL=[unc['total_demand_bounds']['lower_factor']*x for x in sd]
    hU=[unc['total_demand_bounds']['upper_factor']*x for x in sd]
    SD=[[sum(S[i][j]*D[j][a] for j in range(n)) for a in range(q)] for i in range(t)]
    AD=[[sum(AA[i][j]*D[j][a] for j in range(n)) for a in range(q)] for i in range(len(P))]
    m=gp.Model('P77_fixed_robust_counterpart');m.Params.Threads=2;m.Params.TimeLimit=3600
    p=m.addVars(len(P),lb=0,ub=1,name='p')
    u1=m.addVars(n,lb=0,name='u1');u2=m.addVars(n,lb=0,name='u2')
    v1=m.addVars(t,lb=0,name='v1');v2=m.addVars(t,lb=0,name='v2');u3=m.addVar(lb=0,name='u3')
    y=m.addVars(6,q,lb=-GRB.INFINITY,name='y')
    norm=m.addVar(lb=0,name='norm_y1')
    m.addGenConstrNorm(norm,[y[0,a] for a in range(q)],2.0,name='norm_definition')
    for a in range(q):
        m.addConstr(y[1,a]==gp.quicksum(D[j][a]*u1[j] for j in range(n)),name=f'DTu1_{a}')
        m.addConstr(y[2,a]==-gp.quicksum(D[j][a]*u2[j] for j in range(n)),name=f'minus_DTu2_{a}')
        m.addConstr(y[3,a]==gp.quicksum(SD[i][a]*v1[i] for i in range(t)),name=f'SDTv1_{a}')
        m.addConstr(y[4,a]==-gp.quicksum(SD[i][a]*v2[i] for i in range(t)),name=f'minus_SDTv2_{a}')
        m.addConstr(y[5,a]==sum(D[j][a] for j in range(n))*u3,name=f'onesDTu3_{a}')
        m.addConstr(gp.quicksum(y[b,a] for b in range(6))==gp.quicksum(AD[i][a]*p[i] for i in range(len(P))),name=f'28g_{a}')
    for h,k in HK:
        m.addConstr(gp.quicksum(p[i] for i,triple in enumerate(P) if triple[:2]==(h,k))==1,name=f'31c_{h}_{k}')
    index={hk:j for j,hk in enumerate(HK)}
    obj=gp.quicksum(beta[i]*(d[index[(h,k)]]*p[i]-ref[i]) for i,(h,k,r) in enumerate(P))
    obj+=rho*norm+gp.quicksum((dU[j]-d[j])*u1[j]+(d[j]-dL[j])*u2[j] for j in range(n))
    obj+=gp.quicksum((hU[i]-sd[i])*v1[i]+(sd[i]-hL[i])*v2[i] for i in range(t))
    obj+=(Gamma-1)*sum(d)*u3+float(par['Z_f_tilde'])
    m.setObjective(obj,GRB.MINIMIZE);m.Params.FeasibilityTol=1e-9;m.Params.OptimalityTol=1e-9;m.Params.NumericFocus=2;m.optimize()
    validation=_validation.audit_gurobi_model(m) if m.SolCount else None
    return {'decision_values':{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},'status':('validation_failed' if validation is not None and not validation['passed'] else {2:'optimal',9:'time_limit',3:'infeasible'}.get(m.Status,str(m.Status))),'validation':validation,'status_code':m.Status,'objective_value':m.ObjVal if m.SolCount else None,
            'path_proportions':{','.join(map(str,P[i])):p[i].X for i in range(len(P))} if m.SolCount else {}}

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('instance');args=parser.parse_args()
    print(json.dumps(solve(json.loads(Path(args.instance).read_text(encoding='utf-8'))),ensure_ascii=False,indent=2))
