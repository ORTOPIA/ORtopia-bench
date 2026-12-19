#!/usr/bin/env python3
import argparse
import itertools
import json
import math
import os
import sys
import time
from pathlib import Path

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def path_get(obj, path):
    cur = obj
    for part in path.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            raise ValueError(f"Missing required field '{path}'")
        cur = cur[part]
    return cur


def token(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), ensure_ascii=False)


def require_list(value, name):
    if not isinstance(value, list):
        raise ValueError(f"Field '{name}' must be an array")
    return value


def validate_unique(values, name):
    seen = set()
    for value in values:
        try:
            k = token(value)
        except Exception as exc:
            raise ValueError(f"Values in '{name}' must be JSON-serializable identifiers: {exc}") from exc
        if k in seen:
            raise ValueError(f"Field '{name}' contains duplicate identifier {value!r}")
        seen.add(k)
    return seen


def edge_key(a, b):
    ta, tb = token(a), token(b)
    return (ta, tb) if ta < tb else (tb, ta)


def parse_edge(e, name):
    if not isinstance(e, list) or len(e) != 2:
        raise ValueError(f"Each edge in '{name}' must be a two-element array")
    if token(e[0]) == token(e[1]):
        raise ValueError(f"Self-loop {e!r} is not allowed in '{name}'")
    return e[0], e[1]


def parse_subset_key(key, name):
    if not isinstance(key, str):
        raise ValueError(f"Keys in '{name}' must be strings containing JSON arrays")
    try:
        value = json.loads(key)
    except Exception as exc:
        raise ValueError(f"Invalid subset key {key!r} in '{name}': {exc}") from exc
    if not isinstance(value, list):
        raise ValueError(f"Subset key {key!r} in '{name}' must decode to an array")
    return value


def validate_subset_mapping(mapping, V, name, value_validator=None):
    if not isinstance(mapping, dict):
        raise ValueError(f"Field '{name}' must be an object")
    vtokens = {token(v) for v in V}
    parsed = {}
    for key, value in mapping.items():
        subset = parse_subset_key(key, name)
        stokens = [token(v) for v in subset]
        if len(stokens) != len(set(stokens)):
            raise ValueError(f"Subset key {key!r} in '{name}' contains duplicates")
        if any(x not in vtokens for x in stokens):
            raise ValueError(f"Subset key {key!r} in '{name}' contains a vertex outside V")
        canonical = frozenset(stokens)
        if canonical in parsed:
            raise ValueError(f"Duplicate subset represented in '{name}'")
        if value_validator is not None:
            value_validator(value, key)
        parsed[canonical] = value
    expected = {frozenset(c) for r in range(len(V) + 1) for c in itertools.combinations([token(v) for v in V], r)}
    if set(parsed) != expected:
        missing = len(expected - set(parsed))
        extra = len(set(parsed) - expected)
        raise ValueError(f"Field '{name}' must contain exactly every subset of V; missing={missing}, extra={extra}")
    return parsed


def status_name(code):
    names = {
        getattr(GRB, n): n.upper()
        for n in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
                  'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
                  'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
                  'INPROGRESS', 'USER_OBJ_LIMIT', 'MEM_LIMIT', 'WORK_LIMIT',
                  'DATALOSS', 'RETRY', 'DELAYED', 'PWL_SOLVED', 'UNKNOWN')
        if hasattr(GRB, n)
    }
    return names.get(code, f'UNRECOGNIZED_STATUS_{code}')


def remaining(start, limit):
    return max(0.0, limit - (time.monotonic() - start))


def safe_get(model, attr):
    try:
        return model.getAttr(attr)
    except Exception:
        return None


def coefficient_stats(model):
    stats = {}
    vals = []
    obj_vals = []
    try:
        for v in model.getVars():
            c = float(v.Obj)
            obj_vals.append(abs(c))
        for c in model.getConstrs():
            row = model.getRow(c)
            for p in range(row.size()):
                vals.append(abs(float(row.getCoeff(p))))
        if obj_vals:
            stats['objective_abs_min'] = min(obj_vals)
            stats['objective_abs_max'] = max(obj_vals)
        if vals:
            stats['linear_abs_min'] = min(vals)
            stats['linear_abs_max'] = max(vals)
        stats['variable_count'] = len(model.getVars())
        stats['constraint_count'] = len(model.getConstrs())
    except Exception:
        pass
    return stats


def build(data):
    for field in ('V', 'E', 'C', 'V_by_color', 't_by_subset'):
        if field not in data:
            raise ValueError(f"Missing required field '{field}'")
    V = require_list(data['V'], 'V')
    C = require_list(data['C'], 'C')
    validate_unique(V, 'V')
    validate_unique(C, 'C')
    vmap = {token(v): v for v in V}
    Eraw = require_list(data['E'], 'E')
    edges, edge_seen = [], set()
    for e in Eraw:
        a, b = parse_edge(e, 'E')
        if token(a) not in vmap or token(b) not in vmap:
            raise ValueError(f"Edge {e!r} contains a vertex outside V")
        k = edge_key(a, b)
        if k in edge_seen:
            raise ValueError(f"Duplicate undirected edge {e!r}")
        edge_seen.add(k)
        edges.append((vmap[token(a)], vmap[token(b)]))
    G = data.get('G', {'V': V, 'E': Eraw})
    if not isinstance(G, dict) or 'V' not in G or 'E' not in G:
        raise ValueError("Field 'G' must contain exact fields 'V' and 'E'")
    if {token(x) for x in require_list(G['V'], 'G.V')} != {token(x) for x in V}:
        raise ValueError("G.V is inconsistent with V")
    gedges = {edge_key(*parse_edge(e, 'G.E')) for e in require_list(G['E'], 'G.E')}
    if gedges != edge_seen:
        raise ValueError("G.E is inconsistent with E")

    by_color = data['V_by_color']
    if not isinstance(by_color, dict):
        raise ValueError("Field 'V_by_color' must be an object")
    color_sets = {}
    for c in C:
        key = str(c)
        if key not in by_color:
            raise ValueError(f"Missing V_by_color entry for color {c!r}")
        vals = require_list(by_color[key], f'V_by_color[{key}]')
        st = validate_unique(vals, f'V_by_color[{key}]')
        if not st.issubset(set(vmap)):
            raise ValueError(f"V_by_color[{key}] contains a vertex outside V")
        color_sets[c] = [vmap[x] for x in st]

    derived = data.get('derived', {})
    if not isinstance(derived, dict):
        raise ValueError('derived must be an object when supplied')
    Nraw = derived.get('N', {str(v): [b if token(a)==token(v) else a
                                    for a,b in edges if token(v) in (token(a),token(b))]
                           for v in V})
    if not isinstance(Nraw, dict):
        raise ValueError("Field 'derived.N' must be an object")
    neighbors = {}
    expected_neighbors = {token(v): set() for v in V}
    for a, b in edges:
        expected_neighbors[token(a)].add(token(b))
        expected_neighbors[token(b)].add(token(a))
    for v in V:
        key = str(v)
        if key not in Nraw:
            raise ValueError(f"Missing derived.N entry for vertex {v!r}")
        vals = require_list(Nraw[key], f'derived.N[{key}]')
        st = validate_unique(vals, f'derived.N[{key}]')
        if st != expected_neighbors[token(v)]:
            raise ValueError(f"derived.N[{key}] is inconsistent with E")
        neighbors[v] = [vmap[x] for x in st]

    def edge_list_validator(value, key):
        for e in require_list(value, key):
            a, b = parse_edge(e, key)
            if edge_key(a, b) not in edge_seen:
                raise ValueError(f"Edge {e!r} in {key!r} is not in E")

    subsets = [frozenset(c) for r in range(len(V)+1)
               for c in itertools.combinations([token(v) for v in V], r)]
    Eactual = {w: [[a,b] for a,b in edges if token(a) in w and token(b) in w] for w in subsets}
    Dactual = {w: [[a,b] for a,b in edges if (token(a) in w) != (token(b) in w)] for w in subsets}
    Esub = (validate_subset_mapping(derived['E_by_subset'], V, 'derived.E_by_subset', edge_list_validator)
            if 'E_by_subset' in derived else Eactual)
    Dsub = (validate_subset_mapping(derived['delta_by_subset'], V, 'derived.delta_by_subset', edge_list_validator)
            if 'delta_by_subset' in derived else Dactual)
    def validate_t(value, key):
        if isinstance(value, bool) or not isinstance(value, (int,float)) or not math.isfinite(value):
            raise ValueError('t_by_subset must contain finite numerical values: '+key)
    Tsub = validate_subset_mapping(data['t_by_subset'], V, 't_by_subset', validate_t)
    edge_by_key = {edge_key(a, b): (a, b) for a, b in edges}
    Esub_keys = {}
    for subset, value in Esub.items():
        actual = {edge_key(a, b) for a, b in edges if token(a) in subset and token(b) in subset}
        supplied = {edge_key(*parse_edge(e, 'derived.E_by_subset')) for e in value}
        if actual != supplied:
            raise ValueError("derived.E_by_subset is inconsistent with E")
        Esub_keys[subset] = tuple(supplied)
    for subset, value in Dsub.items():
        actual = {edge_key(a, b) for a, b in edges if (token(a) in subset) != (token(b) in subset)}
        supplied = {edge_key(*parse_edge(e, 'derived.delta_by_subset')) for e in value}
        if actual != supplied:
            raise ValueError("derived.delta_by_subset is inconsistent with E")

    m = gp.Model('alpha_beta_gamma')
    alpha = {v: m.addVar(vtype=GRB.BINARY, name=f"alpha[{v}]") for v in V}
    beta = {v: m.addVar(vtype=GRB.BINARY, name=f"beta[{v}]") for v in V}
    gamma = {edge_key(a, b): m.addVar(vtype=GRB.BINARY, name=f"gamma[{a},{b}]") for a, b in edges}
    m.update()
    m.setObjective(gp.quicksum(alpha[a] * beta[b] + alpha[b] * beta[a] for a, b in edges), GRB.MAXIMIZE)
    m.addConstr(gp.quicksum(alpha[v] for v in V) >= 1, name='nonempty-alpha')
    m.addConstr(gp.quicksum(beta[v] for v in V) >= 1, name='nonempty-beta')
    for v in V:
        m.addConstr(beta[v] <= 1 - alpha[v], name=f'beta-disjoint[{v}]')
        m.addConstr(beta[v] <= gp.quicksum(alpha[u] for u in neighbors[v]), name=f'beta-adjacent[{v}]')
        if neighbors[v]:
            m.addConstr(beta[v] >= gp.quicksum(alpha[u] for u in neighbors[v]) / len(neighbors[v]) - alpha[v], name=f'beta-forced[{v}]')
    for c in C:
        vals = color_sets[c]
        if vals:
            m.addConstr(gp.quicksum(beta[v] for v in vals) / len(vals) <= gp.quicksum(alpha[v] for v in vals), name=f'color-lower[{c}]')
            m.addConstr(gp.quicksum(alpha[v] for v in vals) <= 1, name=f'color-upper[{c}]')
    m.addConstr(gp.quicksum(gamma[edge_key(a, b)] for a, b in edges) == len(V) - 2, name='tree-count')
    for subset in sorted(Esub, key=lambda x: (len(x), sorted(x))):
        # Forest inequalities apply only to nonempty vertex subsets.
        if not subset:
            continue
        name = 'acyclicity[' + ','.join(sorted(subset)) + ']'
        m.addConstr(gp.quicksum(gamma[k] for k in Esub_keys[subset]) <= len(subset) - 1, name=name)
    for a, b in edges:
        g = gamma[edge_key(a, b)]
        m.addConstr(alpha[a] + alpha[b] - 2 * alpha[a] * alpha[b] <= 1 - g, name=f'same-component[{a},{b}]')
    for subset, tv in Tsub.items():
        if float(tv) <= len(Dactual[subset]):
            inside = [v for v in V if token(v) in subset]
            outside = [v for v in V if token(v) not in subset]
            m.addConstr(gp.quicksum(alpha[v] for v in outside) + gp.quicksum(1 - alpha[v] for v in inside) >= 1, name='nogood[' + ','.join(sorted(subset)) + ']')
    m.Params.Threads = 2
    m.Params.MIPGap = 0
    m.Params.NonConvex = 2
    m.Params.PreQLinearize = 1
    return m, alpha, beta, gamma


"""Per-instance native solve deadline, shared by building, retries and solver children."""
import os as _budget_os
import time as _budget_time


def _begin_case_budget(seconds):
    if not 0 < seconds <= 3600:
        raise ValueError("The per-instance time limit must be in (0, 3600] seconds")
    _budget_os.environ["BENCHMARK_CASE_DEADLINE"] = str(_budget_time.monotonic() + seconds)


def _case_seconds_left():
    end = _budget_os.environ.get("BENCHMARK_CASE_DEADLINE")
    if end is None:
        return 3600.
    remaining = float(end) - _budget_time.monotonic()
    if remaining <= 0:
        raise TimeoutError("The per-instance time limit was reached")
    return remaining


def _solver_memory_gb():
    # Gurobi's soft limit protects one machine's physically available memory
    # and Windows commit headroom, while retaining an available incumbent.
    if _budget_os.name == "nt":
        import ctypes
        from ctypes import wintypes
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length",wintypes.DWORD),("load",wintypes.DWORD),
                        *[(k,ctypes.c_ulonglong) for k in ("physical","free_physical","commit","free_commit","virtual","free_virtual","extended")]]
        state=MemoryStatus()
        state.length=ctypes.sizeof(state)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
            raise OSError("GlobalMemoryStatusEx failed")
        available=min(state.free_physical,state.free_commit)
    else:
        available=_budget_os.sysconf("SC_AVPHYS_PAGES")*_budget_os.sysconf("SC_PAGE_SIZE")
    # Leave one fifth for the serialized result, independent checks and host process.
    return max(0.01,0.8*available/1e9)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--instance', required=True)
    ap.add_argument('--output', required=True)
    ap.add_argument('--time-limit', required=True, type=float)
    ap.add_argument('--validate-only', action='store_true')
    args = ap.parse_args()
    start = time.monotonic()
    data = None
    iid = None
    model = None
    nonnegative_limit = max(0.0, args.time_limit)
    shutdown_allowance = min(30.0, max(1.0, 0.10 * nonnegative_limit), 0.50 * nonnegative_limit)
    deadline = start + args.time_limit
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {}, 'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': {}, 'error': None}
    try:
        if args.time_limit < 0 or not math.isfinite(args.time_limit):
            raise ValueError('--time-limit must be a finite nonnegative number')
        with open(args.instance, 'r', encoding='utf-8') as f:
            data = json.load(f)
        iid = data.get('metadata', {}).get('instance_id')
        result['instance_id'] = iid
        if data.get('graph_encoding')=='six_color_district_ring_v1':
            import district_forest
            n,width=district_forest.geometry(data)
            if args.validate_only:
                result=dict(status='VALIDATED',instance_id=iid,solver_metadata=dict(original_graph_decisions=27*n+int(width.sum())))
            else:
                _begin_case_budget(args.time_limit)
                result=district_forest.solve(data,_case_seconds_left,_solver_memory_gb)
                result['instance_id']=iid
            with open(args.output,'w',encoding='utf8') as target:json.dump(result,target,separators=(',',':'),allow_nan=False)
            return
        if data.get('graph_encoding')=='clique_with_peripheral_vertex':
            from clique_forest import graph_arrays,optimize_graph
            if args.validate_only:
                a,b=graph_arrays(data)
                result=dict(status='VALIDATED',instance_id=iid,solver_metadata={'original_graph_decisions':len(a)+2*len(data['V'])})
            else:
                _begin_case_budget(args.time_limit)
                result=optimize_graph(data,_case_seconds_left,_solver_memory_gb)
                result['instance_id']=iid
            with open(args.output,'w',encoding='utf8') as target:json.dump(result,target,separators=(',',':'),allow_nan=False)
            return
        model, alpha, beta, gamma = build(data)
        result['solver_metadata']['coefficient_statistics'] = coefficient_stats(model)
        result['solver_metadata']['numerical_warnings'] = []
        if args.validate_only:
            result.update(status='VALIDATED', error=None, objective_value=None, variables={})
        else:
            budget_margin = min(0.1, max(0.01, shutdown_allowance * 0.25))
            solve_deadline = deadline - shutdown_allowance - budget_margin

            def stop_on_budget(cb_model, where):
                if time.monotonic() >= solve_deadline:
                    cb_model.terminate()

            available = max(0.0, solve_deadline - time.monotonic())
            model.Params.TimeLimit = available
            model.Params.Threads = 2
            model.Params.InfUnbdInfo = 1
            checked_optimize(model,stop_on_budget)
            initial = model.Status
            result['solver_metadata']['initial_status'] = status_name(initial)
            rechecks = []
            available = max(0.0, deadline - time.monotonic() - shutdown_allowance - budget_margin)
            if initial == GRB.INF_OR_UNBD and available > 0.1:
                model.Params.DualReductions = 0
                model.Params.TimeLimit = available
                model.reset()
                checked_optimize(model,stop_on_budget)
                rechecks.append({'parameter_changes': {'DualReductions': 0}, 'raw_status': model.Status, 'status': status_name(model.Status), 'incumbent_found': bool(getattr(model, 'SolCount', 0) > 0)})
            elif initial == GRB.INF_OR_UNBD:
                result['solver_metadata']['diagnostics_skipped_due_to_budget'] = ['INF_OR_UNBD status recheck']
            result['solver_metadata']['status_rechecks'] = rechecks
            result['solver_metadata']['raw_status'] = model.Status
            result['status'] = status_name(model.Status)
            solcount = int(getattr(model, 'SolCount', 0))
            result['solver_metadata']['sol_count'] = solcount
            if solcount > 0:
                result['objective_value'] = float(model.ObjVal)
                result['validation'] = model._full_constraint_validation
                result['variables'] = {'alpha': {str(v): float(alpha[v].X) for v in alpha}, 'beta': {str(v): float(beta[v].X) for v in beta}, 'gamma': {str(k): float(gamma[k].X) for k in gamma}}
                result['mip_gap'] = float(model.MIPGap) if model.IsMIP else None
                for attr, key in ((GRB.Attr.ConstrVio, 'constr_vio'), (GRB.Attr.BoundVio, 'bound_vio'), (GRB.Attr.IntVio, 'int_vio')):
                    val = safe_get(model, attr)
                    if val is not None:
                        result['solver_metadata'][key] = float(val)
            if model.Status == GRB.INFEASIBLE:
                result['solver_metadata']['diagnostics_skipped_due_to_budget'] = ['IIS computation']
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = str(exc)
        if model is not None:
            try:
                result['solver_metadata']['raw_status'] = model.Status
                result['solver_metadata']['status'] = status_name(model.Status)
            except Exception:
                pass
    result['runtime_seconds'] = time.monotonic() - start
    try:
        payload = json.dumps(result, indent=2, allow_nan=False)
        with open(args.output, 'w', encoding='utf-8') as f:
            f.write(payload)
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        raise


if __name__ == '__main__':
    main()
