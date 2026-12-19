#!/usr/bin/env python3
"""Exact continuous nonconvex quadratic implementation of the canonical model."""
import argparse
import json
import math
import time
import threading
import traceback
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
from selected_model_check import check_fitting


def require(obj, key, path):
    if not isinstance(obj, dict) or key not in obj:
        raise ValueError('Missing required field: ' + path)
    return obj[key]


def identifiers(value, path):
    if not isinstance(value, list) or any(not isinstance(x, str) for x in value):
        raise ValueError(path + ' must be an array of strings')
    if len(set(value)) != len(value):
        raise ValueError(path + ' contains duplicate identifiers')
    return value


def validate(data):
    meta = require(data, 'metadata', 'metadata')
    for key in ['instance_id', 'size', 'scale', 'seed', 'generator']:
        require(meta, key, 'metadata.' + key)
    for key in ['instance_id', 'size', 'generator']:
        if not isinstance(meta[key], str):
            raise ValueError('metadata.' + key + ' must be a string')
    for key in ['scale', 'seed']:
        if type(meta[key]) is not int:
            raise ValueError('metadata.' + key + ' must be an integer')
    if meta['size'] not in ['small', 'medium', 'large']:
        raise ValueError('metadata.size must be small, medium, or large')
    sets = require(data, 'index_sets', 'index_sets')
    M = identifiers(require(sets, 'M', 'index_sets.M'), 'index_sets.M')
    D = identifiers(require(sets, 'D', 'index_sets.D'), 'index_sets.D')
    J = require(sets, 'J', 'index_sets.J')
    if not isinstance(J, dict) or set(J) != set(M):
        raise ValueError('index_sets.J must have exactly the keys in index_sets.M')
    I = []
    seen = set()
    for m in M:
        identifiers(J[m], 'index_sets.J[' + repr(m) + ']')
        if not J[m]:
            raise ValueError('J_m must be nonempty for group ' + repr(m))
        for i in J[m]:
            if i not in seen:
                seen.add(i)
                I.append(i)
    q = require(data, 'q', 'q')
    if type(q) is not int or q < 1:
        raise ValueError('q must be a positive integer')
    obs = require(data, 'observations', 'observations')
    if not isinstance(obs, dict) or set(obs) != seen:
        raise ValueError('observations must have exactly the keys in the union of J_m')
    for i in I:
        vec = obs[i]
        if not isinstance(vec, list) or len(vec) != q:
            raise ValueError('observations[' + repr(i) + '] must have length q')
        for x in vec:
            if type(x) not in (int, float) or not math.isfinite(x):
                raise ValueError('Observation coordinates must be finite real numbers: ' + repr(i))
    N = len(D)*q + len(D)*sum(len(J[m]) for m in M) + len(D)*len(M) + 1 + len(D)*len(I)
    if meta['scale'] != N:
        raise ValueError('metadata.scale must equal the specified lifted scale N=' + str(N))
    size = 'small' if N <= 1000 else ('medium' if N <= 10000 else 'large')
    if meta['size'] != size:
        raise ValueError('metadata.size is inconsistent with computed scale N=' + str(N))
    return M, D, J, I, q, obs


def status_name(code):
    for name in ['LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
                 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
                 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
                 'WORK_LIMIT', 'MEM_LIMIT']:
        if getattr(GRB, name, None) == code:
            return name
    return 'STATUS_' + str(code)


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    result = dict(instance_id=None, status='ERROR', objective_value=None, variables={},
                  runtime_seconds=None, mip_gap=None, solver_metadata={'raw_status': None}, error=None)
    md = result['solver_metadata']
    md['status_rechecks'] = []
    md['diagnostics_skipped_due_to_budget'] = []
    model = None
    deadline = start + args.time_limit
    shutdown_reserve = min(0.5 * args.time_limit, max(2.0, 0.2 * args.time_limit))
    def remaining():
        return max(0.0, deadline - time.monotonic() - shutdown_reserve)
    def attr(name):
        try:
            val = model.getAttr(name)
            if isinstance(val, float) and not math.isfinite(val):
                return None
            return val
        except (gp.GurobiError, AttributeError):
            return None
    try:
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be finite and positive')
        with open(args.instance, encoding='utf-8') as f:
            data = json.load(f)
        require(require(data, 'metadata', 'metadata'), 'instance_id', 'metadata.instance_id')
        result['instance_id'] = data["metadata"]["instance_id"]
        M, D, J, I, q, obs = validate(data)
        model = gp.Model('scenario_distribution_fitting')
        model.Params.NonConvex = 2
        model.Params.Threads = 2
        model.Params.Heuristics = 0
        model.Params.TimeLimit = remaining()
        try:
            model.Params.InfUnbdInfo = 1
        except gp.GurobiError as exc:
            md['inf_unbd_info_unavailable'] = str(exc)
        md['formulation_choice'] = 'Final exact nonconvex quadratic lifting; experimental use not established. Free residual auxiliaries avoid expansion of squared distances.'
        md['gurobi_version'] = list(gp.gurobi.version())
        md['index_order'] = {'M': M, 'D': D, 'I': I}
        v, w, p, s, residual = {}, {}, {}, {}, {}
        for a, d in enumerate(D):
            for k in range(q):
                v[d, k] = model.addVar(lb=0, name='representative[%d,%d]' % (a, k+1))
        for b, m in enumerate(M):
            for a, d in enumerate(D):
                p[d, m] = model.addVar(lb=0, name='probability[%d,%d]' % (a, b))
            for c, i in enumerate(J[m]):
                for a, d in enumerate(D):
                    w[d, i, m] = model.addVar(lb=0, name='assignment[%d,%d,%d]' % (a, c, b))
        t = model.addVar(lb=-GRB.INFINITY, name='t')
        for a, d in enumerate(D):
            for c, i in enumerate(I):
                s[d, i] = model.addVar(lb=0, name='squared_distance[%d,%d]' % (a, c))
                for k in range(q):
                    r = model.addVar(lb=-GRB.INFINITY, name='residual[%d,%d,%d]' % (a, c, k+1))
                    residual[d, i, k] = r
                    model.addConstr(r == v[d, k] - obs[i][k], name='residual_definition[%d,%d,%d]' % (a, c, k+1))
                model.addQConstr(s[d, i] == gp.quicksum(residual[d, i, k]*residual[d, i, k] for k in range(q)),
                                 name='squared_distance_definition[%d,%d]' % (a, c))
        for b, m in enumerate(M):
            for c, i in enumerate(J[m]):
                model.addConstr(gp.quicksum(w[d, i, m] for d in D) == 1,
                                name='assignment_normalization[%d,%d]' % (b, c))
            for a, d in enumerate(D):
                model.addConstr(p[d, m] == gp.quicksum(w[d, i, m] for i in J[m])/len(J[m]),
                                name='probability_definition[%d,%d]' % (a, b))
        terms = gp.QuadExpr()
        for m in M:
            for i in J[m]:
                for d in D:
                    terms += w[d, i, m]*s[d, i]
        model.addQConstr(t == terms, name='objective_value_equality')
        model.setObjective(t, GRB.MINIMIZE)
        model.update()
        md['coefficient_statistics'] = {}
        for name in ['NumVars', 'NumConstrs', 'NumQConstrs', 'NumNZs', 'MinCoeff', 'MaxCoeff',
                     'MinQCCoeff', 'MaxQCCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                     'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound']:
            value = attr(name)
            if value is not None:
                md['coefficient_statistics'][name] = value
        warnings = []
        def callback(mdl, where):
            if remaining() <= 0:
                mdl.terminate()
            if where == GRB.Callback.MESSAGE:
                msg = mdl.cbGet(GRB.Callback.MSG_STRING).strip()
                if any(word in msg.lower() for word in ['warning', 'numerical', 'large coefficient', 'ill-condition']):
                    warnings.append(msg)
        md['numerical_warnings'] = warnings
        def optimize_with_budget():
            # TimeLimit and callbacks alone can leave long native operations
            # without a timely external termination request.
            stopped = threading.Event()
            def monitor():
                if stopped.wait(remaining()):
                    return
                while not stopped.is_set():
                    model.terminate()
                    if stopped.wait(0.05):
                        return
            model.Params.TimeLimit = remaining()
            watcher = threading.Thread(target=monitor, daemon=True)
            watcher.start()
            try:
                checked_optimize(model,callback)
            finally:
                stopped.set()
                watcher.join()
        if args.validate_only:
            result['status'] = 'VALIDATED'
            md['raw_status'] = int(model.Status)
        else:
            optimize_with_budget()
            if model.Status == GRB.INF_OR_UNBD:
                md['initial_status'] = {'raw_status': int(model.Status), 'status': status_name(model.Status)}
                if remaining() > 0.1:
                    model.Params.DualReductions = 0
                    model.reset()
                    budget = remaining()
                    model.Params.TimeLimit = budget
                    optimize_with_budget()
                    md['status_rechecks'].append({'parameter_changes': {'DualReductions': 0, 'TimeLimit': budget},
                                                 'raw_status': int(model.Status), 'status': status_name(model.Status),
                                                 'incumbent_found': model.SolCount > 0})
                else:
                    md['diagnostics_skipped_due_to_budget'].append('INF_OR_UNBD recheck')
            code = int(model.Status)
            md['raw_status'] = code
            result['status'] = status_name(code)
            md['sol_count'] = int(model.SolCount)
            if model.SolCount > 0:
                result['objective_value'] = attr('ObjVal')
                result['mip_gap'] = attr('MIPGap')
                solution_vars = model.getVars()
                result['variables'] = dict(zip(model.getAttr('VarName', solution_vars),
                                               model.getAttr('X', solution_vars)))
                result['validation'] = check_fitting(M,D,J,q,obs,result['variables'],model.ObjVal)
                result['coded_model_validation'] = model._full_constraint_validation
                if not result['validation']['passed']:raise ValueError('Selected original cubic TeX constraint check failed')
                for key, name in [('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')]:
                    if remaining() <= 0.1:
                        md['diagnostics_skipped_due_to_budget'].append(name)
                        continue
                    val = attr(name)
                    if val is not None:
                        md[key] = val
            if code == GRB.INFEASIBLE:
                md['diagnostics_skipped_due_to_budget'].append('IIS')
            md['optimization_runtime_seconds'] = attr('Runtime')
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = str(exc)
        md['exception_type'] = type(exc).__name__
        md['traceback'] = traceback.format_exc()
        if model is not None:
            try:
                md['raw_status'] = int(model.Status)
            except (gp.GurobiError, AttributeError):
                pass
    finally:
        result['runtime_seconds'] = time.monotonic() - start
        with open(args.output, 'w', encoding='utf-8') as f:
            json.dump(result, f, separators=(',', ':'), ensure_ascii=False, allow_nan=False)
            f.write('\n')
        if model is not None:
            model.dispose()


if __name__ == '__main__':
    main()
