#!/usr/bin/env python3
"""05_solver.py: exact registered-uniform formulation of full contract design (7).

The retailer's local optimization is eliminated using the uniform-law derivation
in the specification. No threshold-only supplier problem, discretization, big-M,
or necessary-only supplier optimality conditions are substituted.
"""
import argparse
import json
import math
import re
import sys
import time
from pathlib import Path


DESCRIPTORS = {
    'f': 'f(x)=1/U for 0<x<U; f(x)=0 for x<0 or x>U; endpoint values immaterial to integration',
    'bar_F': 'bar_F(x)=1 for x<0; bar_F(x)=1-x/U for 0<=x<U; bar_F(x)=0 for x>=U',
    'h': 'h(x)=1/(U-x) for 0<x<U; right limit at 0 is 1/U; undefined at zero survival',
    'g': 'g(x)=x/(U-x) for 0<x<U; right limit at 0 is 0',
    'hat_F_b': 'hat_F_b(x)=1-(1+alpha_b)*x/U for 0<x<U; bank-recovery right derivative at 0 is 1',
}
CDF = r'\begin{cases}0&x<0\\x/U&0\le x<U\\1&x\ge U\end{cases}'


def compact(s):
    return re.sub(r'\s+', '', s)


def field(data, path):
    value = data
    for key in path.split('.'):
        if not isinstance(value, dict) or key not in value:
            raise ValueError('Missing required field: ' + path)
        value = value[key]
    return value


def number(data, path):
    value = field(data, path)
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(path + ' must be a finite JSON number')
    try:
        value = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(path + ' must be a finite representable number') from exc
    if not math.isfinite(value):
        raise ValueError(path + ' must be finite')
    return value


def validate(data):
    if not isinstance(data, dict):
        raise ValueError('Instance must be a JSON object')
    for path in ('metadata.instance_id', 'metadata.size', 'metadata.generator'):
        if not isinstance(field(data, path), str):
            raise ValueError(path + ' must be a string')
    if field(data, 'metadata.size') not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    for path in ('metadata.scale', 'metadata.seed'):
        v = field(data, path)
        if isinstance(v, bool) or not isinstance(v, int):
            raise ValueError(path + ' must be an integer')
    if field(data, 'metadata.scale') < 1:
        raise ValueError('metadata.scale must be at least 1')
    vals = {k: number(data, k) for k in ('c', 'K', 'alpha_b', 'alpha_t', 'p', 's', 'r_f')}
    if not 0 < vals['c'] <= 1:
        raise ValueError('Unsupported exact adapter domain: require 0<c<=1')
    if vals['K'] <= 0:
        raise ValueError('K must be strictly positive')
    for k in ('alpha_b', 'alpha_t'):
        if not 0 <= vals[k] <= 1:
            raise ValueError(k + ' must belong to [0,1]')
    for k, expected in (('p', 1), ('s', 0), ('r_f', 0)):
        if vals[k] != expected:
            raise ValueError(k + ' must equal ' + str(expected))
    demand = field(data, 'demand')
    if not isinstance(demand, dict) or set(demand) != {'cdf_latex', 'constants'}:
        raise ValueError('demand must contain exactly cdf_latex and constants')
    expr = field(data, 'demand.cdf_latex')
    if not isinstance(expr, str) or not expr.strip():
        raise ValueError('demand.cdf_latex must be a nonempty string')
    if compact(expr) != compact(CDF):
        raise ValueError('Unsupported demand representation: an exact adapter is available only for the registered Uniform[0,U] CDF; no approximation will be used')
    constants = field(data, 'demand.constants')
    if not isinstance(constants, dict) or set(constants) != {'U'}:
        raise ValueError('Registered uniform demand.constants must contain exactly U')
    vals['U'] = number(data, 'demand.constants.U')
    if vals['U'] <= 0:
        raise ValueError('demand.constants.U must be strictly positive')
    derived = field(data, 'derived')
    if not isinstance(derived, dict) or set(derived) != set(DESCRIPTORS):
        raise ValueError('derived must contain exactly f, bar_F, h, g, and hat_F_b')
    for k, descriptor in DESCRIPTORS.items():
        v = field(data, 'derived.' + k)
        if not isinstance(v, str) or compact(v) != compact(descriptor):
            raise ValueError('derived.' + k + ' does not match the registered exact uniform descriptor: ' + descriptor)
    return vals


def build(gp, v):
    G = gp.GRB
    c, K, a, at, U = (v[k] for k in ('c', 'K', 'alpha_b', 'alpha_t', 'U'))
    m = gp.Model('full_supplier_contract_uniform')
    m.Params.NonConvex = 2
    m.Params.Threads = 2
    m.Params.FeasibilityTol = 1e-9
    m.Params.OptimalityTol = 1e-9
    m.Params.IntFeasTol = 1e-9
    m.Params.NodefileStart = 0.5
    # MemLimit and SoftMemLimit are deliberately left at their unlimited defaults.
    wc = m.addVar(lb=c, ub=1, name='w_c')
    wt = m.addVar(lb=c, ub=1, name='w_t')
    q = m.addVar(lb=0, name='q_w')
    qc = m.addVar(lb=0, name='q_c_w')
    qt = m.addVar(lb=0, name='q_t_w')
    b = m.addVar(lb=0, name='theta_b_w')
    t = m.addVar(lb=0, name='theta_t_w')
    z0 = m.addVar(vtype=G.BINARY, name='z_0')
    zb = m.addVar(vtype=G.BINARY, name='z_b')
    zt = m.addVar(vtype=G.BINARY, name='z_t')
    r = {j: m.addVar(lb=-G.INFINITY, name='r_' + str(j)) for j in range(1, 14)}
    # Nine shared rows. Envelope bounds apply only to induced responses.
    m.addConstr(wc <= wt, name='ordered_contract_prices')
    m.addConstr(qc <= q, name='response_cash_quantity_domain')
    m.addConstr(qt == q - qc, name='response_quantity_split')
    m.addConstr(t >= b, name='response_threshold_order')
    m.addQConstr(t == b + wt * qt, name='response_repayment_identity_eq1')
    m.addConstr(q <= U, name='uniform_response_order_envelope')
    m.addConstr(t <= q, name='uniform_response_threshold_envelope')
    m.addConstr((1 + a) * b <= U, name='uniform_efficient_bank_root')
    m.addConstr(z0 + zb + zt == 1, name='endogenous_response_regime')
    # R is the exact expected recovery, including zero; marginal is its right
    # derivative at zero. Neither a density endpoint nor a loan rate is assigned.
    R = b - ((1 + a) / (2 * U)) * b * b
    marginal = 1 - ((1 + a) / U) * b
    residuals = {
        1: q - U * (1 - wc), 2: qc - q, 3: b, 4: t,
        5: K - wc * q, 6: qc - q, 7: t - b,
        8: wc * q - K - R,
        9: (1 - q / U) * marginal - wc * (1 - b / U),
        10: wt * marginal - wc, 11: wt * marginal - wc,
        12: wc * qc - K - R,
        13: wt * (1 - t / U) - (1 - q / U),
    }
    quadratic = {5, 8, 9, 10, 11, 12, 13}
    for j in range(1, 14):
        name = 'uniform_residual_definition_' + str(j)
        if j in quadratic:
            m.addQConstr(r[j] == residuals[j], name=name)
        else:
            m.addConstr(r[j] == residuals[j], name=name)
    # Closed branch blocks meet only at identical economic responses. Ordinary
    # linear indicators activate unrestricted polynomial residual auxiliaries.
    for j in range(1, 14):
        z = z0 if j <= 5 else (zb if j <= 10 else zt)
        sense = G.GREATER_EQUAL if j in (5, 10) else G.EQUAL
        m.addGenConstrIndicator(z, True, r[j], sense, 0,
                                name='uniform_response_activation_' + str(j))
    delta = t - b
    # Exact integral in (7) on 0<=b<=t<=U, without substituting (8).
    m.setObjective(-c * q + wc * qc + ((1 - at) / (2 * U)) * delta * delta
                   + delta * (1 - t / U), G.MAXIMIZE)
    m.update()
    counts = (m.NumVars, m.NumConstrs, m.NumQConstrs, m.NumGenConstrs)
    if counts != (23, 14, 8, 13):
        raise RuntimeError('Exact construction count mismatch: ' + repr(counts))
    return m


def optional_attr(model, name):
    try:
        value = model.getAttr(name)
        if isinstance(value, (int, float)) and math.isfinite(value):
            return value
    except Exception:
        pass
    return None


def status_name(G, code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT')
    for name in names:
        if getattr(G, name, None) == code:
            return name
    return 'STATUS_' + str(code)


def reject_constant(value):
    raise ValueError('Invalid nonfinite JSON numeric token: ' + value)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': {'raw_status': None, 'status_rechecks': [],
                                  'requested_solver_time_seconds': None,
                                  'consumed_solver_time_seconds': 0.0},
              'error': None}
    meta = result['solver_metadata']
    model = None
    consumed = 0.0
    warnings = []
    gp = None

    def timed_call(fn):
        nonlocal consumed
        start = time.perf_counter()
        try:
            return fn()
        finally:
            consumed += time.perf_counter() - start
            meta['consumed_solver_time_seconds'] = consumed
            result['runtime_seconds'] = consumed

    try:
        raw = Path(args.instance).read_bytes()
        data = json.loads(raw.decode('utf-8'), parse_constant=reject_constant)
        iid = field(data, 'metadata.instance_id')
        if not isinstance(iid, str):
            raise ValueError('metadata.instance_id must be a string')
        result['instance_id'] = iid
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be finite and strictly positive')
        meta['requested_solver_time_seconds'] = args.time_limit
        values = validate(data)
        if len(raw) > 16384:
            raise ValueError('Serialized instance exceeds the specified 16384-byte engineering budget')
        import gurobipy as gp
        G = gp.GRB
        meta['gurobi_version'] = list(gp.gurobi.version())
        meta['formulation'] = 'Full equation (7); exact registered-uniform global retailer-response MIQCP'
        meta['scope'] = 'All three financing branches; no equations (9)-(13), conditional Theta restriction, or root-selection supplier surrogate'
        model = build(gp, values)
        model.Params.TimeLimit = args.time_limit
        try:
            model.Params.InfUnbdInfo = 1
            meta['inf_unbd_info'] = 1
        except gp.GurobiError as exc:
            meta['inf_unbd_info_unavailable'] = str(exc)
        meta['parameters'] = {'NonConvex': 2, 'Threads': 2, 'NodefileStart': 0.5,
                              'TimeLimit': args.time_limit,
                              'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited'}
        stats = {}
        for name in ('NumVars', 'NumBinVars', 'NumIntVars', 'NumConstrs',
                     'NumQConstrs', 'NumGenConstrs', 'NumNZs', 'NumQNZs',
                     'NumQCNZs', 'MinCoeff', 'MaxCoeff', 'MinRHS', 'MaxRHS',
                     'MinBound', 'MaxBound', 'MinObjCoeff', 'MaxObjCoeff',
                     'MinQObjCoeff', 'MaxQObjCoeff', 'MinQCCoeff', 'MaxQCCoeff',
                     'MinQCLCoeff', 'MaxQCLCoeff', 'MinQCRHS', 'MaxQCRHS'):
            val = optional_attr(model, name)
            if val is not None:
                stats[name] = val
        meta['model_statistics'] = stats
        meta['raw_status'] = int(model.Status)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
        else:
            def callback(m, where):
                if where == G.Callback.MESSAGE:
                    message = m.cbGet(G.Callback.MSG_STRING).strip()
                    low = message.lower()
                    if any(word in low for word in ('warning', 'numerical', 'ill-condition', 'quad precision', 'large matrix', 'large rhs', 'large bound')):
                        warnings.append(message)

            # The first solve always receives the full requested budget.
            timed_call(lambda: model.optimize(callback))
            first_code = int(model.Status)
            if first_code == G.INF_OR_UNBD:
                meta['initial_status'] = {'raw_status': first_code,
                                          'status': status_name(G, first_code)}
                remaining = args.time_limit - consumed
                if remaining > 0:
                    model.Params.DualReductions = 0
                    model.Params.TimeLimit = remaining
                    model.reset()
                    record = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining}}
                    meta['status_rechecks'].append(record)
                    try:
                        timed_call(lambda: model.optimize(callback))
                    finally:
                        record['raw_status'] = int(model.Status)
                        record['status'] = status_name(G, int(model.Status))
                        record['incumbent_found'] = model.SolCount > 0
                else:
                    meta['status_recheck_skipped'] = 'No remaining Gurobi computation budget'
            code = int(model.Status)
            result['status'] = status_name(G, code)
            meta['raw_status'] = code
            meta['sol_count'] = int(model.SolCount)
            if model.SolCount > 0:
                result['objective_value'] = float(model.ObjVal)
                result['variables'] = {v.VarName: float(v.X) for v in model.getVars()}
                result['mip_gap'] = optional_attr(model, 'MIPGap')
                for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                    val = optional_attr(model, attr)
                    if val is not None:
                        meta[key] = val
            bound = optional_attr(model, 'ObjBound')
            if bound is not None:
                meta['objective_bound'] = bound
            if code == G.INFEASIBLE:
                remaining = args.time_limit - consumed
                if remaining > 0:
                    model.Params.TimeLimit = remaining
                    meta['iis_time_limit'] = remaining
                    try:
                        timed_call(model.computeIIS)
                        names = []
                        for attr, objs, nameattr in (
                            ('IISConstr', model.getConstrs(), 'ConstrName'),
                            ('IISQConstr', model.getQConstrs(), 'QCName'),
                            ('IISGenConstr', model.getGenConstrs(), 'GenConstrName')):
                            for obj in objs:
                                if obj.getAttr(attr):
                                    names.append(obj.getAttr(nameattr))
                        meta['iis_constraint_names'] = names
                        meta['iis_variable_bounds'] = [
                            {'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)}
                            for v in model.getVars() if v.IISLB or v.IISUB]
                        meta['iis_minimal'] = bool(model.IISMinimal)
                    except Exception as exc:
                        meta['iis_error'] = str(exc)
                else:
                    meta['iis_skipped'] = 'No remaining Gurobi computation budget'
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        if model is not None:
            try:
                meta['raw_status'] = int(model.Status)
            except Exception:
                pass
    finally:
        meta['consumed_solver_time_seconds'] = consumed
        meta['numerical_warnings'] = list(dict.fromkeys(warnings))
        if result['runtime_seconds'] is None:
            result['runtime_seconds'] = consumed
        output = Path(args.output)
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        if model is not None:
            model.dispose()
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
