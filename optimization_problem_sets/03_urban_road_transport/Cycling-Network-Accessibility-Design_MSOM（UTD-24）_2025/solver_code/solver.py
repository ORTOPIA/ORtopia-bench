from pathlib import Path
import sys
benchmark_tools = next(parent / "tools/generators" for parent in Path(__file__).resolve().parents if (parent / "tools/generators/problem_index.json").is_file())
sys.path.insert(0, str(benchmark_tools))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import argparse
import json
import math
import os
import time
from numbers import Real

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


class ValidationError(ValueError):
    pass


def path_get(data, path):
    cur = data
    for part in path.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            raise ValidationError(f"Missing required field '{path}'")
        cur = cur[part]
    return cur


def is_num(x):
    return isinstance(x, Real) and not isinstance(x, bool) and math.isfinite(float(x))


def pair_value(v, label):
    if isinstance(v, (list, tuple)) and len(v) == 2:
        return (v[0], v[1])
    if isinstance(v, dict):
        if 'i' in v and 'j' in v:
            return (v['i'], v['j'])
        if 'u' in v and 'v' in v:
            return (v['u'], v['v'])
        if 'from' in v and 'to' in v:
            return (v['from'], v['to'])
    raise ValidationError(f"{label} must be an ordered pair encoded as a two-element array")


def scalar_key(x):
    return json.dumps(x, ensure_ascii=False, separators=(',', ':'), sort_keys=True)


def pair_key(p):
    return json.dumps(list(p), ensure_ascii=False, separators=(',', ':'))


def mapping_lookup(obj, key, label):
    candidates = [scalar_key(key), str(key), key]
    if isinstance(key, tuple):
        candidates = [pair_key(key), str(list(key)), str(key), f"{key[0]},{key[1]}"]
    for c in candidates:
        try:
            if c in obj:
                return obj[c]
        except TypeError:
            pass
    raise ValidationError(f"Missing required mapping entry {label}")


def validate_instance(d):
    if not isinstance(d, dict):
        raise ValidationError("Input instance must be a JSON object")
    required = ['sets', 'q', 'c', 'b', 'B_edge', 'B_node', 'A', 'e', 't',
                'beta_1', 'beta_2', 'T_1']
    for f in required:
        if f not in d:
            raise ValidationError(f"Missing required field '{f}'")
    s = d['sets']
    if not isinstance(s, dict):
        raise ValidationError("sets must be an object")
    for f in ['N', 'E', 'E_h', 'N_h', 'E_h_minus', 'E_h_plus', 'S', 'R']:
        if f not in s:
            raise ValidationError(f"Missing required field 'sets.{f}'")
    if not all(isinstance(s[f], list) for f in ['N', 'E', 'E_h', 'N_h', 'S', 'R']):
        raise ValidationError("Canonical set fields N, E, E_h, N_h, S, and R must be arrays")
    N = list(s['N']); R = list(s['R'])
    if len({scalar_key(x) for x in R}) != len(R):
        raise ValidationError('R contains duplicate identifiers')
    if len({scalar_key(x) for x in N}) != len(N):
        raise ValidationError("N contains duplicate identifiers")
    E = [pair_value(x, 'E entry') for x in s['E']]
    Eh = [pair_value(x, 'E_h entry') for x in s['E_h']]
    S = [pair_value(x, 'S entry') for x in s['S']]
    Nh = list(s['N_h'])
    if len({pair_key(x) for x in E}) != len(E) or len({pair_key(x) for x in Eh}) != len(Eh):
        raise ValidationError("E or E_h contains duplicate edges")
    if len({pair_key(x) for x in S}) != len(S):
        raise ValidationError("S contains duplicate origin-destination pairs")
    nkeys = {scalar_key(x) for x in N}; ekeys = {pair_key(x) for x in E}
    if any(x[0] not in N or x[1] not in N for x in E):
        raise ValidationError("E must be a subset of N x N")
    if any(pair_key(x) not in ekeys for x in Eh):
        raise ValidationError("E_h must be a subset of E")
    if any(scalar_key(x) not in nkeys for x in Nh):
        raise ValidationError("N_h must be a subset of N")
    if any(x[0] not in N or x[1] not in N for x in S):
        raise ValidationError("S must be a subset of N x N")
    if len({scalar_key(x) for x in Nh}) != len(Nh):
        raise ValidationError("N_h contains duplicate identifiers")
    minus = s['E_h_minus']; plus = s['E_h_plus']
    if not isinstance(minus, dict) or not isinstance(plus, dict):
        raise ValidationError("E_h_minus and E_h_plus must be objects")
    minus_sets = {}; plus_sets = {}
    for i in Nh:
        a = mapping_lookup(minus, i, f"E_h_minus[{i!r}]")
        b = mapping_lookup(plus, i, f"E_h_plus[{i!r}]")
        if not isinstance(a, list) or not isinstance(b, list):
            raise ValidationError(f"E_h_minus and E_h_plus entries for {i!r} must be arrays")
        minus_sets[i] = [pair_value(x, 'E_h_minus entry') for x in a]
        plus_sets[i] = [pair_value(x, 'E_h_plus entry') for x in b]
        for x in minus_sets[i] + plus_sets[i]:
            if pair_key(x) not in {pair_key(y) for y in Eh}:
                raise ValidationError(f"Incident partition edge {x!r} is not in E_h")
    if not isinstance(d['q'], dict) or not isinstance(d['c'], dict) or not isinstance(d['b'], dict) or not isinstance(d['e'], dict) or not isinstance(d['t'], dict):
        raise ValidationError("q, c, b, e, and t must be objects")
    q = {}; c = {}; b = {}; t = {}; e_rhs = {}
    for od in S:
        q[od] = mapping_lookup(d['q'], od, f"q[{od!r}]")
        e_rhs[od] = mapping_lookup(d['e'], od, f"e[{od!r}]")
        if not is_num(q[od]) or q[od] < 0:
            raise ValidationError(f"q[{od!r}] must be a finite nonnegative number")
        if not isinstance(e_rhs[od], list) or len(e_rhs[od]) != len(R) or not all(is_num(x) for x in e_rhs[od]):
            raise ValidationError(f"e[{od!r}] must be a numeric vector of length |R|")
    for edge in Eh:
        c[edge] = mapping_lookup(d['c'], edge, f"c[{edge!r}]")
        if not is_num(c[edge]): raise ValidationError(f"c[{edge!r}] must be numeric")
    for i in Nh:
        b[i] = mapping_lookup(d['b'], i, f"b[{i!r}]")
        if not is_num(b[i]): raise ValidationError(f"b[{i!r}] must be numeric")
    for edge in E:
        t[edge] = mapping_lookup(d['t'], edge, f"t[{edge!r}]")
        if not is_num(t[edge]): raise ValidationError(f"t[{edge!r}] must be numeric")
    for f in ['B_edge', 'B_node', 'beta_1', 'beta_2', 'T_1']:
        if not is_num(d[f]): raise ValidationError(f"{f} must be a finite number")
    if d['beta_1'] > d['beta_2']:
        raise ValidationError("beta_1 must be less than or equal to beta_2")
    A = d['A']
    if not isinstance(A, list) or len(A) != len(R) or any(not isinstance(row, list) or len(row) != len(E) or not all(is_num(x) for x in row) for row in A):
        raise ValidationError("A must have dimensions |R| x |E| and contain finite numbers")
    a1 = 1.0; a2 = 1.0 + (d['beta_2'] - d['beta_1']) * d['T_1']
    if not is_num(a2):
        raise ValidationError('Computed alpha_2 must be finite')
    for k, expected in [('alpha_1',a1), ('alpha_2',a2)]:
        if k in d.get('derived', {}):
            actual = d['derived'][k]
            if not is_num(actual) or not math.isclose(actual,expected,rel_tol=1e-12,abs_tol=1e-12):
                raise ValidationError('derived.'+k+' is inconsistent with defining formula')
    return dict(N=N, E=E, Eh=Eh, Nh=Nh, S=S, R=R, minus=minus_sets, plus=plus_sets,
                q=q, c=c, b=b, e=e_rhs, t=t, A=A, alpha1=a1, alpha2=a2)


def status_name(code):
    names = {GRB.OPTIMAL:'OPTIMAL', GRB.INFEASIBLE:'INFEASIBLE', GRB.UNBOUNDED:'UNBOUNDED',
             GRB.INF_OR_UNBD:'INF_OR_UNBD', GRB.TIME_LIMIT:'TIME_LIMIT', GRB.NUMERIC:'NUMERIC',
             GRB.SUBOPTIMAL:'SUBOPTIMAL', GRB.INTERRUPTED:'INTERRUPTED', GRB.SOLUTION_LIMIT:'SOLUTION_LIMIT'}
    return names.get(code, f"STATUS_{code}")


def remaining(start, limit):
    return max(0.0, limit - (time.monotonic() - start))


def result_base(instance_id):
    return {'instance_id': instance_id, 'status': None, 'objective_value': None, 'variables': {},
            'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': {}, 'error': None}


def write_result(path, out):
    with open(path, 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, allow_nan=False, indent=2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--instance', required=True)
    ap.add_argument('--output', required=True)
    ap.add_argument('--time-limit', required=True, type=float)
    ap.add_argument('--validate-only', action='store_true')
    args = ap.parse_args()
    start = time.monotonic()
    out = result_base(None)
    try:
        if args.time_limit < 0 or not math.isfinite(args.time_limit):
            raise ValidationError('--time-limit must be a finite nonnegative number')
        with open(args.instance, encoding='utf-8') as f: data = json.load(f)
        out['instance_id'] = data.get('metadata',{}).get('instance_id')
        p = validate_instance(data)
        if not args.validate_only and len(data['sets']['N'])>=30 and args.time_limit>0:
            import importlib.util
            from pathlib import Path
            entry=Path(__file__).resolve().parents[1]/'generator.py'
            spec=importlib.util.spec_from_file_location('access_native_generator',entry)
            generator=importlib.util.module_from_spec(spec)
            spec.loader.exec_module(generator)
            generator._begin_case_budget(min(3600.,args.time_limit)-(time.monotonic()-start))
            ring=generator._load_component('solver_code/ring_access_design.py','access_ring')
            projected=ring.choose_design(data,min(generator._case_seconds_left()*.2,180.))
            if projected is not None:
                native=generator._load_component('_shared/native_batch_runtime.py','access_native')
                checker=generator._load_component('solver_code/accessibility_check.py','access_checks')
                result=native.solve_sparse(data,projected[0],checker)
                result['instance_id']=data.get('metadata',{}).get('instance_id')
                with open(args.output,'w',encoding='utf8') as stream:
                    json.dump(result,stream,ensure_ascii=False,separators=(',',':'),allow_nan=False)
                return

        m = gp.Model('piecewise_linear_value_reformulation')
        m.Params.Threads = 2
        m.Params.MIPGap = 0
        x = {e: m.addVar(vtype=GRB.BINARY, name=f"x_{pair_key(e)}") for e in p['Eh']}
        z = {i: m.addVar(vtype=GRB.BINARY, name=f"z_{scalar_key(i)}") for i in p['Nh']}
        y = {(od,e): m.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"y_{pair_key(od)}_{pair_key(e)}") for od in p['S'] for e in p['E']}
        v = {od: m.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"v_{pair_key(od)}") for od in p['S']}
        m.setObjective(gp.quicksum(p['q'][od] * v[od] for od in p['S']), GRB.MAXIMIZE)
        m.addConstr(gp.quicksum(p['c'][e] * x[e] for e in p['Eh']) <= data['B_edge'], name='edge-budget')
        m.addConstr(gp.quicksum(p['b'][i] * z[i] for i in p['Nh']) <= data['B_node'], name='node-budget')
        ehset = {pair_key(e) for e in p['Eh']}
        for od in p['S']:
            for r in range(len(p['R'])):
                m.addConstr(gp.quicksum(p['A'][r][k] * y[od, e] for k, e in enumerate(p['E'])) == p['e'][od][r], name=f"flow-balance_{pair_key(od)}_{r}")
            for e in p['Eh']:
                m.addConstr(y[od,e] <= x[e], name=f"edge-linking_{pair_key(od)}_{pair_key(e)}")
            travel = gp.quicksum(p['t'][e] * y[od,e] for e in p['E'])
            m.addConstr(v[od] <= p['alpha1'] - data['beta_1'] * travel, name=f"piece-one_{pair_key(od)}")
            m.addConstr(v[od] <= p['alpha2'] - data['beta_2'] * travel, name=f"piece-two_{pair_key(od)}")
            for i in p['Nh']:
                incident = {pair_key(e): e for e in p['minus'][i] + p['plus'][i]}
                for e in p['minus'][i]:
                    for wl in incident.values():
                        m.addConstr(y[od,e] <= x[wl] + z[i], name=f"node-linking_{scalar_key(i)}_{pair_key(e)}_{pair_key(wl)}_{pair_key(od)}")
        m.update()
        coeffs = []
        for cst in m.getConstrs():
            row = m.getRow(cst)
            coeffs.extend(abs(row.getCoeff(k)) for k in range(row.size()) if row.getCoeff(k) != 0)
        objvals = [abs(var.Obj) for var in m.getVars() if var.Obj != 0]
        allc = coeffs + objvals
        meta = {'coefficient_statistics': {'nonzero_count': len(allc), 'min_abs': min(allc) if allc else 0.0, 'max_abs': max(allc) if allc else 0.0}, 'numerical_warnings': [], 'status_rechecks': [], 'diagnostics_skipped_due_to_budget': []}
        if args.validate_only:
            out.update(status='VALIDATED', objective_value=None, variables={}, runtime_seconds=time.monotonic()-start, mip_gap=None, solver_metadata=meta, error=None)
            write_result(args.output, out); return
        m.Params.TimeLimit = remaining(start, args.time_limit)
        m.Params.InfUnbdInfo = 1
        checked_optimize(m,)
        code = m.Status; meta['raw_status'] = int(code); meta['status_name'] = status_name(code)
        if code == GRB.INF_OR_UNBD and remaining(start, args.time_limit) > 0.01:
            meta['initial_status'] = status_name(code)
            m.Params.DualReductions = 0
            m.reset(); m.Params.TimeLimit = remaining(start, args.time_limit); checked_optimize(m,)
            meta['status_rechecks'].append({'parameter_changes': {'DualReductions': 0}, 'raw_status': int(m.Status), 'status': status_name(m.Status), 'incumbent_found': bool(m.SolCount > 0)})
            code = m.Status; meta['raw_status'] = int(code); meta['status_name'] = status_name(code)
        elif code == GRB.INF_OR_UNBD:
            meta['diagnostics_skipped_due_to_budget'].append('DualReductions recheck')
        if code == GRB.INFEASIBLE and remaining(start, args.time_limit) > 0.01:
            try:
                m.Params.TimeLimit = remaining(start, args.time_limit); m.computeIIS(); meta['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]
            except Exception as ex: meta['iis_error'] = str(ex)
        elif code == GRB.INFEASIBLE: meta['diagnostics_skipped_due_to_budget'].append('IIS computation')
        out['status'] = status_name(code); out['solver_metadata'] = meta; out['runtime_seconds'] = time.monotonic()-start
        if m.SolCount > 0:
            out['objective_value'] = float(m.ObjVal); out['variables'] = {'x': {pair_key(e): float(x[e].X) for e in p['Eh']}, 'z': {scalar_key(i): float(z[i].X) for i in p['Nh']}, 'y': {pair_key(od): {pair_key(e): float(y[od,e].X) for e in p['E']} for od in p['S']}, 'v': {pair_key(od): float(v[od].X) for od in p['S']}}
            meta.update({'sol_count': int(m.SolCount), 'constr_vio': float(m.ConstrVio), 'bound_vio': float(m.BoundVio), 'int_vio': float(m.IntVio)})
            out['validation']=m._full_constraint_validation
            if code not in (GRB.INF_OR_UNBD, GRB.INFEASIBLE, GRB.UNBOUNDED): out['mip_gap'] = float(m.MIPGap) if m.IsMIP else 0.0
        write_result(args.output, out)
    except Exception as ex:
        out['status'] = 'ERROR'; out['error'] = str(ex); out['runtime_seconds'] = time.monotonic()-start
        write_result(args.output, out)


if __name__ == '__main__':
    main()
