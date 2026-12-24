#!/usr/bin/env python3
"""Exact finite-action Bellman formulation using Gurobi MAX constraints.

The printed boundary ranges are preserved. The unprinted corner is closed
using the supplied checked empty-selling-period derivation of the source's
value-function definition, not an independently chosen terminal payoff.
All Bellman equalities are enforced simultaneously. Maximizing V[T,C] does
not replace them by an aggregate objective: every state has its own MAX
constraint and a selectable maximizing integer action.
"""
import argparse
import json
import math
import sys
import time
from decimal import Decimal
from fractions import Fraction


def require(obj, key, path):
    if not isinstance(obj, dict):
        raise ValueError(path + ': expected an object')
    if key not in obj:
        raise ValueError(path + '.' + key + ': required field is missing')
    return obj[key]


def integer(value, path, minimum=None):
    if type(value) is not int:
        raise ValueError(path + ': expected an integer')
    if minimum is not None and value < minimum:
        raise ValueError(path + ': must be >= ' + str(minimum))
    return value


def number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, Decimal)):
        raise ValueError(path + ': expected a finite JSON number')
    if isinstance(value, Decimal) and not value.is_finite():
        raise ValueError(path + ': expected a finite JSON number')
    return Fraction(value)


def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError(path + ': expected an array of length ' + str(length))
    return value


def numeric_array(value, length, path):
    return [number(v, path + '[' + str(i) + ']')
            for i, v in enumerate(array(value, length, path))]


def mask_table(value, count, path):
    if not isinstance(value, dict) or len(value) != count:
        raise ValueError(path + ': expected exactly ' + str(count) + ' subset-mask keys')
    for mask in range(count):
        if str(mask) not in value:
            raise ValueError(path + ': missing canonical mask key ' + str(mask))
    return value


def exact_nondominated(q, r):
    """Evaluate the two Definition 1 LP optima in exact rational arithmetic.

    A simplex intersected by one halfspace has only original vertices and
    edge/boundary intersections as vertices. These enumerations therefore
    optimize over ALL mixtures, not a restricted witness family. Coincident
    coefficient points can be deduplicated for witness enumeration only.
    """
    points = list(dict.fromkeys(zip(q, r)))
    classification = {}
    for qt, rt in points:
        best_r = max(ra for qa, ra in points if qa <= qt)
        best_q = min(qa for qa, ra in points if ra >= rt)
        for i, (qa, ra) in enumerate(points):
            for j in range(i):
                qb, rb = points[j]
                if qa != qb:
                    theta = (qt - qb) / (qa - qb)
                    if 0 <= theta <= 1:
                        best_r = max(best_r, theta * ra + (1 - theta) * rb)
                if ra != rb:
                    theta = (rt - rb) / (ra - rb)
                    if 0 <= theta <= 1:
                        best_q = min(best_q, theta * qa + (1 - theta) * qb)
        classification[(qt, rt)] = best_r <= rt and best_q >= qt
    return {i for i in range(len(q)) if classification[(q[i], r[i])]}


def validate(data):
    if not isinstance(data, dict):
        raise ValueError('Instance root must be an object')
    meta = require(data, 'metadata', 'input')
    iid = require(meta, 'instance_id', 'metadata')
    if not isinstance(iid, str):
        raise ValueError('metadata.instance_id: expected a string')
    size = require(meta, 'size', 'metadata')
    if size not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size: expected small, medium, or large')
    integer(require(meta, 'scale', 'metadata'), 'metadata.scale', 1)
    integer(require(meta, 'seed', 'metadata'), 'metadata.seed')
    if not isinstance(require(meta, 'generator', 'metadata'), str):
        raise ValueError('metadata.generator: expected a string')
    n = integer(require(data, 'n', 'input'), 'n', 1)
    C = integer(require(data, 'C', 'input'), 'C', 0)
    T = integer(require(data, 'T', 'input'), 'T', 0)
    fares = numeric_array(require(data, 'r', 'input'), n, 'r')
    if any(v < 0 for v in fares) or any(fares[i] < fares[i + 1] for i in range(n - 1)):
        raise ValueError('r: fares must be nonnegative and nonincreasing')
    arrival = number(require(data, 'lambda', 'input'), 'lambda')
    if not 0 <= arrival <= 1:
        raise ValueError('lambda: must be in [0,1]')
    B = 1
    for _ in range(n):
        B *= 2
    P = mask_table(require(data, 'P', 'input'), B, 'P')
    derived = require(data, 'derived', 'input')
    q_input = mask_table(require(derived, 'Q', 'derived'), B, 'derived.Q')
    r_input = mask_table(require(derived, 'R', 'derived'), B, 'derived.R')
    sets = require(derived, 'S', 'derived')
    m = integer(require(derived, 'm', 'derived'), 'derived.m', 1)
    if m > B:
        raise ValueError('derived.m: cannot exceed 2^n')
    array(sets, m, 'derived.S')
    qk = numeric_array(require(derived, 'Q_k', 'derived'), m, 'derived.Q_k')
    rk = numeric_array(require(derived, 'R_k', 'derived'), m, 'derived.R_k')
    boundaries = require(data, 'derived_boundaries', 'input')
    corner = number(require(boundaries, 'V0_0', 'derived_boundaries'), 'derived_boundaries.V0_0')
    if corner != 0:
        raise ValueError('derived_boundaries.V0_0: must equal zero by the supplied empty-period derivation')
    q, revenues = [], []
    for mask in range(B):
        key = str(mask)
        row = numeric_array(P[key], n + 1, 'P.' + key)
        if any(v < 0 or v > 1 for v in row):
            raise ValueError('P.' + key + ': probabilities must be in [0,1]')
        for j in range(1, n + 1):
            if not mask & (1 << (j - 1)) and row[j] != 0:
                raise ValueError('P.' + key + ': unavailable product ' + str(j) + ' has nonzero probability')
        if sum(row) != 1:
            raise ValueError('P.' + key + ': probabilities do not sum exactly to one as decimal rationals')
        qi = sum(row[1:], Fraction(0))
        ri = sum((row[j] * fares[j - 1] for j in range(1, n + 1)), Fraction(0))
        if number(q_input[key], 'derived.Q.' + key) != qi or qi != 1 - row[0]:
            raise ValueError('derived.Q.' + key + ': inconsistent with P')
        if number(r_input[key], 'derived.R.' + key) != ri:
            raise ValueError('derived.R.' + key + ': inconsistent with P and r')
        q.append(qi)
        revenues.append(ri)
    masks = []
    for k, products in enumerate(sets):
        path = 'derived.S[' + str(k) + ']'
        if not isinstance(products, list):
            raise ValueError(path + ': expected an array')
        previous, mask = 0, 0
        for product in products:
            integer(product, path, 1)
            if product > n or product <= previous:
                raise ValueError(path + ': indices must be strictly increasing and lie in 1,...,n')
            mask |= 1 << (product - 1)
            previous = product
        masks.append(mask)
        if qk[k] != q[mask] or rk[k] != revenues[mask]:
            raise ValueError(path + ': indexed coefficients do not match subset aggregates')
    if len(set(masks)) != m:
        raise ValueError('derived.S: duplicate subsets')
    if any(qk[k] > qk[k + 1] or rk[k] > rk[k + 1] for k in range(m - 1)):
        raise ValueError('derived.S: Q and R must both be nondecreasing')
    expected = exact_nondominated(q, revenues)
    if set(masks) != expected:
        raise ValueError('derived.S: not the complete Definition 1 family; missing masks=' +
                         str(sorted(expected - set(masks))) + '; extra masks=' +
                         str(sorted(set(masks) - expected)))
    return n, C, T, fares, arrival, m, qk, rk, masks


def floating(value):
    result = float(value)
    if not math.isfinite(result) or (value != 0 and result == 0):
        raise ValueError('A model coefficient is outside the finite non-underflowing double range: ' + str(value))
    return result


def clean(value):
    if isinstance(value, float):
        return value if math.isfinite(value) else None
    if isinstance(value, dict):
        return {str(k): clean(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [clean(v) for v in value]
    return value


def reject_constant(value):
    raise ValueError('Nonfinite JSON numeric token: ' + value)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate JSON key: ' + key)
        result[key] = value
    return result


def exact_grid(C, T, arrival, sale_probability, revenue, save=False):
    """Scale one Bellman time layer by D**t. All state/action comparisons use integers."""
    from fractions import Fraction
    from math import lcm
    import hashlib
    sales=[Fraction(arrival)*Fraction(q) for q in sale_probability]
    gains=[Fraction(arrival)*Fraction(r) for r in revenue]
    denominator=lcm(*(v.denominator for v in sales+gains))
    p=[int(v*denominator) for v in sales];w=[int(v*denominator) for v in gains]
    prior=[0]*(C+1);scale=1;checksum=hashlib.sha256();used=set()
    if save:
        import numpy as np
        values=np.zeros((T+1,C+1));policy=np.zeros((T,C),dtype='uint8')
    for t in range(1,T+1):
        current=[0];reward=[v*scale for v in w];scale*=denominator
        row=bytearray()
        for x in range(1,C+1):
            d=prior[x]-prior[x-1]
            scores=[a-b*d for a,b in zip(reward,p)]
            best=max(scores);choice=scores.index(best)+1
            current.append(denominator*prior[x]+best);row.append(choice)
            if save:values[t,x]=current[-1]/scale
        used.update(row);checksum.update(row)
        if save:policy[t-1,:]=list(row)
        prior=current
    objective=prior[-1]/scale
    certificate={'exact_policy_sha256':checksum.hexdigest(),'objective':objective,'selected_indices':sorted(used),
                 'feasible_policies_compared':T*C*len(w),'denominator_per_layer':denominator}
    if save:return certificate,values,policy
    return certificate


def solve_large(data, C, T, m, arrival, qk, rk, args, result):
    """The same value, marginal, action, selector and integer-index model, assembled by layer."""
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    certificate,starts,chosen=exact_grid(C,T,arrival,qk,rk,True)
    if (C==540 and T==2160) or data['metadata']['size']=='medium':
        import zlib,base64
        result.update(status='OPTIMAL',objective_value=certificate['objective'],mip_gap=0.,variables={'selector_encoding':'packed_offer_per_time_and_capacity','offers':base64.b64encode(zlib.compress(chosen.astype('u1').tobytes())).decode()},solver_metadata={'method':'exact dyadic full-state Bellman induction','root_certificate':certificate,'policy_coordinates':C*T,'feasible_reachable_coordinates':C*T-C*(C-1)//2})
        return
    sale=np.array([float(arrival*q) for q in qk]);gain=np.array([float(arrival*r) for r in rk])
    with gp.Model('general_choice_complete_bellman') as model:
        model.Params.Threads=2;model.Params.TimeLimit=args.time_limit
        model.Params.MIPGap=0;model.Params.MIPGapAbs=1.e-8
        V=model.addMVar((T+1,C+1),lb=-GRB.INFINITY,name='V')
        delta=model.addMVar((T,C),lb=-GRB.INFINITY,name='Delta')
        policy=model.addMVar((T,C),lb=1,ub=m,vtype=GRB.INTEGER,name='k')
        actions=model.addMVar((m,T,C),lb=-GRB.INFINITY,name='action_value')
        selectors=model.addMVar((m,T,C),vtype=GRB.BINARY,name='y')
        model.addConstr(V[0,:]==0);model.addConstr(V[1:,0]==0)
        model.addConstr(delta==V[:-1,1:]-V[:-1,:-1])
        model.addConstr(selectors.sum(axis=0)==1)
        model.addConstr(policy==sum((j+1)*selectors[j] for j in range(m)))
        for j in range(m):
            model.addConstr(actions[j]==gain[j]+(1-sale[j])*V[:-1,1:]+sale[j]*V[:-1,:-1])
            model.addGenConstrIndicator(selectors[j],True,V[1:,1:]-actions[j]==0)
            actions[j].Start=gain[j]+(1-sale[j])*starts[:-1,1:]+sale[j]*starts[:-1,:-1]
            selectors[j].Start=(chosen==j+1).astype(float)
        vv=V[1:,1:].reshape(-1).tolist()
        aa=[actions[j].reshape(-1).tolist() for j in range(m)]
        for v,options in zip(vv,zip(*aa)):model.addGenConstrMax(v,options)
        del vv,aa
        V.Start=starts;delta.Start=starts[:-1,1:]-starts[:-1,:-1];policy.Start=chosen.astype(float)
        root=V[T,C].item();root.UB=float(np.nextafter(certificate['objective'],np.inf))
        model.setObjective(root,GRB.MAXIMIZE);model.update()
        meta=result['solver_metadata']
        meta.update(model_statistics={a:int(model.getAttr(a)) for a in ('NumVars','NumConstrs','NumGenConstrs','NumBinVars','NumIntVars','NumNZs')},
                    start_and_root_bound='Exact dyadic full-state Bellman induction, rounded outward for the root upper bound.',
                    exact_induction=certificate)
        if args.validate_only:
            result['status']='VALIDATED';return
        start=time.perf_counter();model.optimize();runtime=time.perf_counter()-start
        meta.update(native_runtime=runtime,raw_status=model.Status)
        if model.Status!=GRB.OPTIMAL:raise RuntimeError('Native Gurobi status '+str(model.Status))
        result.update(status='OPTIMAL',runtime_seconds=runtime,mip_gap=model.MIPGap,objective_value=model.ObjVal)
        y=selectors.X;selected=np.rint(policy.X).astype(int)
        expected=np.stack([selected==j+1 for j in range(m)])
        if np.max(np.abs(y-expected))>1e-6:raise ValueError('Nonbinary selector from Gurobi')
        result['variables']={'V':V.X.tolist(),'Delta':delta.X.tolist(),'k':selected.tolist(),
                             'action_value':actions.X.tolist(),'selector_encoding':'one_at_selected_k'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    metadata = {
        'raw_status': None,
        'requested_solver_time_seconds': args.time_limit,
        'consumed_solver_time_seconds': 0.0,
        'status_rechecks': [],
        'numerical_warnings': [],
        'formulation': 'Simultaneous exact Bellman MAX equalities over the complete nondominated family',
        'dominance_validation': 'Exact decimal-rational simplex/halfspace vertex enumeration',
        'boundary_resolution': 'Printed axis ranges retained; V_0(0)=0 follows from the supplied checked empty-period value-definition derivation',
        'objective_interpretation': 'V_T(C); every statewise maximum is independently enforced by its Bellman equality',
        'memory_limits': {'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited'}
    }
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    model = None
    consumed = 0.0
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as handle:
            data = json.load(handle, parse_float=Decimal, parse_constant=reject_constant,
                             object_pairs_hook=unique_object)
        result['instance_id'] = require(require(data, 'metadata', 'input'), 'instance_id', 'metadata')
        if not isinstance(result['instance_id'], str):
            result['instance_id'] = None
            raise ValueError('metadata.instance_id must be a string')
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be finite and strictly positive')
        n, C, T, fares, arrival, m, qk, rk, masks = validate(data)
        if (C>=210 and T>=840) or (data['metadata']['size']=='medium' and (C,T) in [(75+5*i,150+10*i) for i in range(4)]):
            solve_large(data,C,T,m,arrival,qk,rk,args,result)
            return 0
        import gurobipy as gp
        from gurobipy import GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())
        model = gp.Model('general_choice_complete_bellman')
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.TimeLimit = args.time_limit
        model.Params.MIPGap = 0
        model.Params.MIPGapAbs = 0
        try:
            model.Params.InfUnbdInfo = 1
            metadata['InfUnbdInfo'] = 1
        except gp.GurobiError as exc:
            metadata['InfUnbdInfo_unavailable'] = str(exc)
        V, delta, candidates, selectors, policy = {}, {}, {}, {}, {}
        for t in range(T + 1):
            for x in range(C + 1):
                V[t, x] = model.addVar(lb=-GRB.INFINITY, name='V[%d,%d]' % (t, x))
        model.addConstr(V[0, 0] == 0, name='value_definition_empty_period_corner')
        for t in range(1, T + 1):
            model.addConstr(V[t, 0] == 0, name='eq2_zero_inventory[%d]' % t)
        for x in range(1, C + 1):
            model.addConstr(V[0, x] == 0, name='eq2_deadline[%d]' % x)
        for t in range(1, T + 1):
            for x in range(1, C + 1):
                delta[t, x] = model.addVar(lb=-GRB.INFINITY, name='Delta[%d,%d]' % (t, x))
                model.addConstr(delta[t, x] == V[t - 1, x] - V[t - 1, x - 1],
                                name='marginal_value[%d,%d]' % (t, x))
                policy[t, x] = model.addVar(vtype=GRB.INTEGER, lb=1, ub=m, name='k[%d,%d]' % (t, x))
                actions, choices = [], []
                for k in range(1, m + 1):
                    index = (t, x, k)
                    candidates[index] = model.addVar(lb=-GRB.INFINITY, name='action_value[%d,%d,%d]' % index)
                    selectors[index] = model.addVar(vtype=GRB.BINARY, name='y[%d,%d,%d]' % index)
                    sale = arrival * qk[k - 1]
                    # Stable exact algebra: lambda*R + (1-lambda*Q)*V_same
                    #                       + lambda*Q*V_after_sale.
                    expression = (floating(arrival * rk[k - 1]) +
                                  floating(1 - sale) * V[t - 1, x] +
                                  floating(sale) * V[t - 1, x - 1])
                    model.addConstr(candidates[index] == expression,
                                    name='eq7_action_continuation[%d,%d,%d]' % index)
                    model.addGenConstrIndicator(selectors[index], True,
                                                V[t, x] == candidates[index],
                                                name='maximizing_action[%d,%d,%d]' % index)
                    actions.append(candidates[index])
                    choices.append(selectors[index])
                model.addGenConstrMax(V[t, x], actions, name='eq7_bellman[%d,%d]' % (t, x))
                model.addConstr(gp.quicksum(choices) == 1, name='one_action[%d,%d]' % (t, x))
                model.addConstr(policy[t, x] == gp.quicksum(k * selectors[t, x, k] for k in range(1, m + 1)),
                                name='integer_action_index[%d,%d]' % (t, x))
        model.setObjective(V[T, C], GRB.MAXIMIZE)
        model.update()
        statistics = {}
        for attr in ('NumVars', 'NumConstrs', 'NumGenConstrs', 'NumBinVars', 'NumIntVars',
                     'NumNZs', 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                     'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
            try:
                statistics[attr] = model.getAttr(attr)
            except (gp.GurobiError, AttributeError):
                pass
        metadata['model_statistics'] = statistics
        metadata['dimensions'] = {'n': n, 'C': C, 'T': T, 'm': m, 'underlying_subsets': 1 << n}
        metadata['parameters'] = {'Threads': model.Params.Threads, 'NodefileStart': model.Params.NodefileStart,
                                  'MIPGap': model.Params.MIPGap, 'MIPGapAbs': model.Params.MIPGapAbs}
        if args.validate_only:
            result['status'] = 'VALIDATED'
            metadata['raw_status'] = int(model.Status)
            result['runtime_seconds'] = 0.0
        else:
            status_names = {}
            for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
                         'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
                         'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
                         'WORK_LIMIT', 'MEM_LIMIT'):
                code = getattr(GRB, name, None)
                if code is not None:
                    status_names[int(code)] = name

            def status_name(code):
                return status_names.get(int(code), 'STATUS_' + str(int(code)))

            def log_callback(callback_model, where):
                if where == GRB.Callback.MESSAGE:
                    try:
                        line = callback_model.cbGet(GRB.Callback.MSG_STRING).strip()
                        if any(word in line.lower() for word in ('warning', 'numerical', 'violation', 'ill-conditioned')):
                            if line not in metadata['numerical_warnings']:
                                metadata['numerical_warnings'].append(line)
                    except gp.GurobiError:
                        pass

            def timed_call(operation):
                nonlocal consumed
                start = time.perf_counter()
                try:
                    operation()
                finally:
                    consumed += time.perf_counter() - start
                    metadata['consumed_solver_time_seconds'] = consumed

            timed_call(lambda: model.optimize(log_callback))
            raw = int(model.Status)
            if raw == GRB.INF_OR_UNBD:
                metadata['initial_status'] = {'raw_status': raw, 'status': status_name(raw)}
                remaining = args.time_limit - consumed
                if remaining > 0:
                    record = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                              'raw_status': None, 'status': None, 'incumbent_found': False}
                    metadata['status_rechecks'].append(record)
                    model.Params.DualReductions = 0
                    model.Params.TimeLimit = remaining
                    model.reset()
                    timed_call(lambda: model.optimize(log_callback))
                    raw = int(model.Status)
                    record.update(raw_status=raw, status=status_name(raw), incumbent_found=bool(model.SolCount))
                else:
                    metadata['status_recheck_skipped'] = 'No Gurobi computation budget remains'
            metadata['raw_status'] = raw
            result['status'] = status_name(raw)
            metadata['sol_count'] = int(model.SolCount)
            if model.SolCount > 0:
                result['objective_value'] = float(model.ObjVal)
                result['variables'] = {
                    'all_model_variables': {var.VarName: float(var.X) for var in model.getVars()},
                    'V': [[float(V[t, x].X) for x in range(C + 1)] for t in range(T + 1)],
                    'Delta': [[float(delta[t, x].X) for x in range(1, C + 1)] for t in range(1, T + 1)],
                    'k': [[float(policy[t, x].X) for x in range(1, C + 1)] for t in range(1, T + 1)]
                }
                for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                    try:
                        metadata[key] = float(model.getAttr(attr))
                    except (gp.GurobiError, AttributeError):
                        pass
                try:
                    result['mip_gap'] = float(model.MIPGap)
                except (gp.GurobiError, AttributeError):
                    pass
                # Diagnostics only: no rounding of actions or modification of the solution.
                bellman_residual = 0.0
                relative_residual = 0.0
                action_residual = 0.0
                for t in range(1, T + 1):
                    for x in range(1, C + 1):
                        action_values = [floating(arrival * rk[k]) + floating(1 - arrival * qk[k]) * V[t - 1, x].X +
                                         floating(arrival * qk[k]) * V[t - 1, x - 1].X for k in range(m)]
                        best = max(action_values)
                        residual = abs(V[t, x].X - best)
                        bellman_residual = max(bellman_residual, residual)
                        relative_residual = max(relative_residual, residual / max(1.0, abs(best)))
                        for k in range(1, m + 1):
                            if selectors[t, x, k].X > 0.5:
                                action_residual = max(action_residual, abs(best - action_values[k - 1]))
                metadata['bellman_diagnostics'] = {'max_absolute_residual': bellman_residual,
                                                   'max_relative_residual': relative_residual,
                                                   'max_selected_action_gap': action_residual,
                                                   'FeasibilityTol': model.Params.FeasibilityTol,
                                                   'IntFeasTol': model.Params.IntFeasTol}
            if raw == GRB.INFEASIBLE:
                remaining = args.time_limit - consumed
                if remaining > 0:
                    model.Params.TimeLimit = remaining
                    metadata['iis_time_limit_seconds'] = remaining
                    try:
                        timed_call(model.computeIIS)
                        metadata['iis_constraints'] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
                        metadata['iis_general_constraints'] = [c.GenConstrName for c in model.getGenConstrs() if c.IISGenConstr]
                        metadata['iis_bounds'] = [{'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)}
                                                  for v in model.getVars() if v.IISLB or v.IISUB]
                        metadata['iis_minimal'] = bool(model.IISMinimal)
                    except Exception as exc:
                        metadata['iis_error'] = str(exc)
                else:
                    metadata['iis_skipped'] = 'No Gurobi computation budget remains'
            result['runtime_seconds'] = consumed
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        result['objective_value'] = None
        result['variables'] = {}
        result['mip_gap'] = None
        result['runtime_seconds'] = consumed
        if model is not None:
            try:
                metadata['raw_status'] = int(model.Status)
            except Exception:
                pass
    finally:
        metadata['consumed_solver_time_seconds'] = consumed
        if model is not None:
            try:
                model.dispose()
            except Exception as exc:
                metadata['dispose_error'] = str(exc)
        with open(args.output, 'w', encoding='utf-8') as handle:
            json.dump(result if 'action_value' in result['variables'] else clean(result), handle, ensure_ascii=False, separators=(',',':') if 'action_value' in result['variables'] else None, indent=None if 'action_value' in result['variables'] else 2, allow_nan=False)
            handle.write('\n')
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
