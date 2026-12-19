"""Fit the complete continuous Section 7 control-band objective with native Gurobi."""
import argparse
from decimal import Decimal
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path
import sys
import time
import gurobipy as gp
from gurobipy import GRB, nlfunc

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'continuous'))
from band_math.brownian_band_certificate import objective, outward


def band_coordinates(model, p, prefix):
    # Individual upper bounds follow from the three source bounds and ordering.
    M = p['M']
    levels = {}
    for key, upper in [('q', min(M, p['u'])), ('Q', M), ('S', M),
                       ('s', min(M, p['d'])), ('Delta', M)]:
        levels[key] = model.addVar(lb=0, ub=upper, name=prefix + key)
    q, Q, S, s, gap = (levels[k] for k in ('q', 'Q', 'S', 's', 'Delta'))
    model.addConstr(Q == q + gap, name=prefix + 'reset_order_and_lower_reset')
    model.addConstr(S == Q + s, name=prefix + 'upper_trigger_reconstruction')
    for key, size in [('q', q), ('s', s)]:
        inverse = model.addVar(lb=0, name=prefix + 'inverse_' + key)
        model.addQConstr(size * inverse == 1, name=prefix + 'strict_positive_' + key)
    return levels


def run(path, time_limit):
    raw=path.read_bytes()
    data=json.loads(raw.decode('utf-8-sig'),parse_float=Decimal)
    p={k:F(data[k]) for k in ('mu','sigma_squared','h','K','k','L','ell','M','u','d')}
    args=[p[k] for k in ('mu','sigma_squared','h','K','k','L','ell')]
    M,u,d,mu,v=(p[k] for k in ('M','u','d','mu','sigma_squared'))
    def evaluate(q,Q,S):
        return objective(*args,q,Q,S,capacity=M,up=u,down=d,tolerance='1e-19')[0]
    q0=min(u,M/4)*3/4
    s0=min(d,M/4)*3/4
    Q0=q0+(M-q0-s0)/3
    S0=Q0+s0
    U=math.ceil(evaluate(q0,Q0,S0).hi)+1
    # B-A=mu for stationary upward and downward volumes. The harmonic
    # identity and the mean value theorem give exp(-|beta|M)<=A/B<=exp(|beta|M).
    # Thus both throughputs exceed |mu|/4^ceil(|beta|M) for nonzero drift.
    # At zero drift each equals v/(S+Q-q)>=v/(2M). g<=U bounds hit frequencies.
    both=min(v/(2*M),abs(mu)/4**math.ceil(abs(2*mu*M/v))) if mu else v/(2*M)
    params={k:float(x) for k,x in p.items()}
    params['derived']={'beta':float(2*mu/v),'sigma_2':float(v)}
    result=dict(instance_id=data['metadata']['instance_id'],instance_sha256=hashlib.sha256(raw).hexdigest(),
                formulation='Full continuous control-band domain and original (39) average cost via Brownian moment and harmonic identities',
                feasible_cutoff=U, native_time_limit_seconds=time_limit)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with gp.Model(env=env) as m:
            m.Params.Threads=1
            m.Params.NonConvex=2
            m.Params.TimeLimit=time_limit
            m.Params.FeasibilityTol=1e-9
            m.Params.OptimalityTol=1e-9
            m.Params.MIPGap=1e-4
            m.Params.SoftMemLimit=.6
            levels=band_coordinates(m,params,'')
            band_objective(m,params,levels)
            m.update()
            for key,charge in (('q','K'),('s','L')):
                floor=float(both*p[charge]/(2*U))
                levels[key].LB=floor
                m.getVarByName('inverse_'+key).UB=2/floor
            for k,charge in (('delta_0','K'),('delta_S','L')):
                m.getVarByName(k).UB=2*float(U/p[charge])
            m.getVarByName('volume_up').UB=2*float(U*u/p['K'])
            m.getVarByName('volume_down').UB=2*float(U*d/p['L'])
            m.getVarByName('g').UB=U
            for k,x in {'q':q0,'Q':Q0,'S':S0,'s':s0,'Delta':Q0-q0}.items():
                levels[k].Start=float(x)
            start=time.perf_counter()
            m.optimize()
            result.update(raw_status=int(m.Status),gurobi_version=list(gp.gurobi.version()),solver_seconds=m.Runtime,
                          wall_seconds=time.perf_counter()-start,incumbents=m.SolCount,branch_nodes=int(m.NodeCount),
                          variables=m.NumVars,linear_constraints=m.NumConstrs,quadratic_constraints=m.NumQConstrs,
                          nonlinear_constraints=m.NumGenConstrs,objective_bound=m.ObjBound)
            result['status']={2:'OPTIMAL',3:'INFEASIBLE',8:'NODE_LIMIT',9:'TIME_LIMIT',
                              12:'NUMERIC',17:'MEM_LIMIT'}.get(m.Status,str(m.Status))
            if m.SolCount:
                q,Q,S=(F(str(levels[k].X)) for k in ('q','Q','S'))
                result.update(native_incumbent=m.ObjVal,native_mip_gap=m.MIPGap,
                              native_coordinates={k:str(x) for k,x in zip(('q','Q','S'),(q,Q,S))})
                result['native_coordinates_exactly_feasible']=0<q<=Q<S<=M and s0>0 and q<=u and S-Q<=d
                q,S=min(q,u,M),min(S,M)
                Q=max(q,Q,S-d)
                policy=evaluate(q,Q,S)
                band=outward(policy,10**18)
                result['verified_feasible_coordinates']={k:str(x) for k,x in zip(('q','Q','S'),(q,Q,S))}
                result['verified_original_cost_interval']=[str(band.lo),str(band.hi)]
                result['absolute_native_vs_verified_cost_error']=abs(m.ObjVal-float((band.lo+band.hi)/2))
    return result


def bounded_exp(model, argument, name):
    # All callers supply nonpositive arguments on the exact band domain.
    value = model.addVar(lb=0, ub=1, name=name)
    model.addGenConstrNL(value, nlfunc.exp(argument), name=name + '_graph')
    return value


def band_objective(model, p, levels):
    q, Q, S, s, gap = (levels[k] for k in ('q', 'Q', 'S', 's', 'Delta'))
    mu, v = p['mu'], p['sigma_squared']
    mean = model.addVar(lb=0, ub=p['M'], name='Z')
    model.addConstr(mean <= S, name='mean_within_trigger')
    low = model.addVar(lb=0, name='delta_0')
    high = model.addVar(lb=0, name='delta_S')
    up = model.addVar(lb=0, name='volume_up')
    down = model.addVar(lb=0, name='volume_down')
    model.addQConstr(up == q * low, name='up_volume_is_size_times_frequency')
    model.addQConstr(down == s * high, name='down_volume_is_size_times_frequency')
    model.addConstr(down == mu + up, name='B3_first_moment')

    if mu == 0:
        # H0 = S+Delta = 2S-s-q > 0. Here up = down = a.
        H0 = S + gap
        model.addQConstr(H0 * up == p['derived']['sigma_2'], name='B4_zero_drift_volume')
        # S^2+SQ+(Q-q)(Q+q) = 3S^2-3Ss+s^2-q^2.
        model.addQConstr(3 * H0 * mean == S * (S + Q) + gap * (Q + q),
                         name='zero_drift_cubic_generator_mean')
    else:
        beta = p['derived']['beta']
        # Scale exp(-beta*x) by exp(beta*anchor)>0. This common factor
        # cancels in C*delta_0=D*delta_S and retains the ordered secants.
        if mu > 0:
            f0 = 1.0
            fq = bounded_exp(model, -beta * q, 'harmonic_q')
            fQ = bounded_exp(model, -beta * Q, 'harmonic_Q')
            fS = bounded_exp(model, -beta * S, 'harmonic_S')
            bounds = (-1, 0)
        else:
            f0 = bounded_exp(model, beta * S, 'harmonic_0')
            fq = bounded_exp(model, beta * (gap + s), 'harmonic_q')
            fQ = bounded_exp(model, beta * s, 'harmonic_Q')
            fS = 1.0
            bounds = (0, 1)
        C = model.addVar(lb=bounds[0], ub=bounds[1], name='C_scaled')
        D = model.addVar(lb=bounds[0], ub=bounds[1], name='D_scaled')
        model.addConstr(C == fq - f0, name='eq39_scaled_C')
        model.addConstr(D == fS - fQ, name='eq39_scaled_D')
        model.addQConstr(C * low == D * high, name='eq23_harmonic_jump_balance')
        model.addQConstr((S + Q) * down - q * up == v + 2 * (mu * mean),
                         name='B4_second_moment')
        # Strict convexity gives s*C-q*D < 0 even for q=Q. B.3 and the
        # harmonic row uniquely determine both frequencies; B.4 fixes Z.

    g = model.addVar(lb=0, name='g')
    cost = (p['h'] * mean + p['K'] * low + p['k'] * up
            + p['L'] * high + p['ell'] * down)
    model.addConstr(g == cost, name='eq39_original_average_cost')
    model.setObjective(g, GRB.MINIMIZE)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--time-limit',type=float,default=120)
    options=parser.parse_args()
    r=run(options.instance,options.time_limit)
    options.output.parent.mkdir(parents=True,exist_ok=True)
    options.output.write_text(json.dumps(r,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(options.instance.stem,r['status'],r['solver_seconds'],r.get('native_mip_gap'),flush=True)
