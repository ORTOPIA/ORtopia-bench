"""Rebuild and inspect the historical mathematical model for a submitted decision."""
from __future__ import annotations
from pathlib import Path
import sys, time, os, math, gzip, hashlib, json, importlib.util, re, pathlib, copy
WORK = Path(__file__).resolve().parent
class ProtocolError(ValueError):
    """A submission was not identified/decoded; no feasibility conclusion."""

    def __init__(self, message, *, category='format_error', **details):
        super().__init__(message)
        self.category = category
        self.message = message
        self.details = details

    def as_dict(self):
        return {'state': self.category, 'passed': False, 'check_completed': False, 'error': self.message, 'details': copy.deepcopy(self.details)}
def sha(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open('rb') as f:
        for block in iter(lambda: f.read(4 * 1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def require_hash(path, expected):
    if not pathlib.Path(path).is_file():
        raise ValueError('Missing required file: ' + str(path))
    if sha(path) != expected:
        raise ValueError('Version/hash mismatch: ' + str(path))

def reject_constant(value):
    raise ValueError('Nonfinite JSON number: ' + value)

def reject_duplicate_pairs(items):
    result = {}
    for k, v in items:
        if k in result:
            raise ValueError('Duplicate JSON key: ' + k)
        result[k] = v
    return result

def read_json(path):
    opener = gzip.open if str(path).lower().endswith('.gz') else open
    with opener(path, 'rt', encoding='utf-8-sig') as f:
        return json.load(f, parse_constant=reject_constant, object_pairs_hook=reject_duplicate_pairs)

def load_module(path, name=None):
    path = pathlib.Path(path)
    sys.path.insert(0, str(path.parent))
    name = name or '_feasibility_' + hashlib.sha256(str(path).encode()).hexdigest()[:16]
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def incomplete_report(value):
    if isinstance(value, dict):
        if value.get('check_completed') is False or value.get('complete_for_coded_model') is False:
            return True
        if value.get('error') or value.get('unsupported'):
            return True
        return any((incomplete_report(v) for v in value.values()))
    if isinstance(value, list):
        return any((incomplete_report(v) for v in value))
    return False
def _finite(value):
    if isinstance(value, dict):
        return all((_finite(v) for v in value.values()))
    if isinstance(value, (list, tuple)):
        return all((_finite(v) for v in value))
    return not isinstance(value, (float, int)) or math.isfinite(value)

class CandidateMismatch(ValueError):
    """Submitted policy or trace contradicts the original replay."""

def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def _full_service_od(model, data, candidate):
    """Replay complete full-length services with compact destination boardings."""
    import numpy as np

    starts = candidate['departures']
    patterns = candidate['short_patterns']
    n = data['n']
    counts = [len(row) for row in starts]
    if len(counts) != 2 or len(patterns) != 2 or any(
            len(patterns[x]) != counts[x] or any(z != 0 for z in patterns[x]) for x in range(2)):
        raise ValueError('Short service requires explicit boarding classes')
    if len(candidate['services']) != sum(counts):
        raise ValueError('Incomplete services')
    if len(candidate['scenario_solutions']) != len(data['scenarios']):
        raise ValueError('Incomplete scenarios')

    def equal(a, b, label):
        a, b = np.asarray(a), np.asarray(b)
        if (a.shape != b.shape or a.dtype.kind not in 'iuf' or not np.isfinite(a).all()
                or np.max(abs(a - b), initial=0.) > 1e-5):
            raise ValueError('Inconsistent submitted ' + label)

    def position(x, j):
        if type(x) is not int or type(j) is not int or x not in (0, 1) or not 0 <= j < counts[x]:
            raise ValueError('Invalid direction or train')
        return (counts[0] if x else 0) + j

    services = []
    for idx, row in enumerate(candidate['services']):
        x, j = row['direction'], row['service']
        if position(x, j) != idx or row['short'] != 0:
            raise ValueError('Wrong full-service identity or order')
        departure = starts[x][j] + np.asarray(data['offsets'][x])
        arrival = departure - data['dwell'][x]
        equal(row['departure'], starts[x][j], 'start')
        equal(row['departures'], departure, 'departure trace')
        equal(row['arrivals'], arrival, 'arrival trace')
        services.append(dict(direction=x, train=j, short=False, passenger_start=0,
                             passenger_end=n-1, physical_start=0, physical_end=n-1,
                             arrival_start=float(arrival[0]), departure_end=float(departure[-1])))
    links, violations = [], []
    for x, j, y, k in candidate['connections']:
        u, v = position(x, j), position(y, k)
        gap = services[v]['arrival_start'] - services[u]['departure_end']
        links.append({'from': u, 'to': v, 'turn_time': gap})
        if gap < data['turn_min'] - 1e-5 or gap > data['turn_max'] + 1e-5:
            violations.append(dict(link=[x, j, y, k], seconds=gap, minimum=data['turn_min'],
                                   maximum=data['turn_max']))
    timetable = dict(departures=starts, short_patterns=patterns, services=services,
                     connections=links, fleet_used=candidate['fleet_used'])
    # A single impossible link suffices even when the boarding data are incomplete.
    if violations:
        return dict(passed=False, feasibility_passed=False, violations=violations[:30],
                    count=len(violations), method='common timetable turnaround limits',
                    reason='Turnaround outside bounds: ' + str(violations[0]))
    common = model.check_solution(dict(data, scenarios=[]),
                                  dict(timetable, scenario_solutions=[], objective_value=0.))
    if not common['passed']:
        return dict(common, feasibility_passed=False, reason='Timetable constraint violation')
    overrides = []
    for s, (src, row) in enumerate(zip(data['scenarios'], candidate['scenario_solutions'])):
        if src['name'] != row['name'] or row['scenario'] != s:
            raise ValueError('Scenario identity mismatch')
        if any(len(row[key]) != 2 for key in ('boardings', 'final_queues', 'loads')):
            raise ValueError('Both directions required')
        for x in range(2):
            k = counts[x]
            a, b = data['short_sections'][x]
            boarding = np.asarray(row['boardings'][x])
            if (boarding.shape != (k,n,n) or boarding.dtype.kind not in 'iuf'
                    or not np.isfinite(boarding).all()):
                raise ValueError('Complete train/station/destination cube required')
            arrivals = np.asarray(src['od_by_slot'][x]).sum(axis=0)
            equal(row['final_queues'][x], arrivals-boarding.sum(axis=0), 'OD queues')
            for j in range(k):
                for i in range(n):
                    # No short services: no transfers, no logit split. Each OD
                    # belongs to exactly one of the two nonempty classes.
                    values = np.zeros((3,n))
                    values[1] = boarding[j,i]
                    if a <= i < b:
                        values[0,i+1:b+1] = boarding[j,i,i+1:b+1]
                        values[1,i+1:b+1] = 0
                    overrides.append(dict(scenario=s, direction=x, station=i, train=j, by_class=values))
    components, directions, _ = model.rail_batch(data, starts, patterns, 'proportional', overrides, trace=True)
    expanded, total = [], 0.
    for s, (src, row) in enumerate(zip(data['scenarios'], candidate['scenario_solutions'])):
        for x in range(2):
            loads = np.zeros((counts[x],n))
            for event in directions[x][s]['events']:
                loads[event['train'],event['station']] = event['load_after']
            equal(row['loads'][x], loads, 'service load')
        metrics = [*components[s], candidate['fleet_used']]
        equal(row['load_penalty'], metrics[0], 'load penalty')
        equal(row['unserved'], metrics[1], 'stranded passengers')
        cost = sum(w*z/h for w,z,h in zip(data['weights'],metrics,data['normalizers'])) / sum(data['weights'])
        expanded.append(dict(name=src['name'], probability=src['probability'], objective_value=cost,
                             components=metrics, directions=[r[s] for r in directions]))
        total += src['probability'] * cost
    proof = model.check_solution(data, dict(timetable, scenario_solutions=expanded, objective_value=total))
    return _check_reported_objective(candidate, proof)


def check_special(context):
    """Return a newly computed report, or None for other problem families."""
    pid = context['problem_id']
    data, result = (context['data'], context['candidate'])
    try:
        if not isinstance(data, dict) or not isinstance(result, dict) or (not _finite(result)):
            raise ValueError('Expected a finite input/result object')
        load = context['load_module']
        solver = Path(context['solver_path'])
        sibling = lambda name: load(solver.with_name(name))
        model = sibling('model_constraints.py')
        if (isinstance(result.get('services'), list) and result['services']
                and isinstance(result['services'][0], dict) and 'service' in result['services'][0]
                and 'train' not in result['services'][0] and 'rail_boarding_plan' not in result):
            return _full_service_od(model, data, result)
        report = model.check_solution(data, result)
        if not isinstance(report, dict) or type(report.get('passed')) is not bool:
            raise ValueError('Checker did not return an explicit boolean verdict')
        return {'passed': report['passed'], 'method': 'current_model_direct_candidate_check', 'problem_id': pid, 'details': report, 'optimization_executed': False}
    except CandidateMismatch as exc:
        return {'passed': False, 'method': 'current_model_direct_candidate_check', 'problem_id': pid, 'violation': str(exc), 'optimization_executed': False}
    except (Exception, AssertionError) as exc:
        return {'passed': False, 'method': 'current_model_direct_candidate_check', 'problem_id': pid, 'error': type(exc).__name__ + ': ' + str(exc), 'optimization_executed': False}

def check(pid, instance, solution, scratch):
    start = time.monotonic()
    pr = WORK.parent
    iid = instance.parent.name
    result_path = solution
    candidate = read_json(solution)
    data = read_json(instance)
    identity = dict(submission_format='legacy', identity_checked=False)
    if 'schema_version' in candidate:
        if candidate.get('schema_version') != 'benchmark.template.v1' or candidate.get('problem_id') != pid or candidate.get('instance_sha256') != sha(instance):
            raise ProtocolError('Wrong template or input identity')
        if candidate.keys() - {'schema_version', 'instance_sha256', 'problem_id', 'decisions', 'instructions'}:
            raise ProtocolError('Unexpected template fields')
        values = candidate.get('decisions')
        if not isinstance(values, dict) or not values:
            raise ProtocolError('Missing decisions')
        candidate = values if any((type(v) not in (float, int) for v in values.values())) else {'decision_values': values}
        identity = dict(submission_format='benchmark.template.v1', identity_checked=True)
    if 'instance_sha256' in candidate:
        candidate = dict(candidate)
        candidate.pop('instance_sha256')
    if 'objective_value' in candidate and 'objective' not in candidate:
        candidate = dict(candidate, objective=candidate['objective_value'])
    solver = pr / 'solver_code/solver_repaired.py'
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_solve', 'function': 'solve', 'kwargs': {}}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, strict_names=True)
    ctx['candidate'] = candidate
    os.chdir(scratch)
    os.environ.pop('REPAIR_MIPSTART_PATH', None)
    try:
        import gurobipy as gp

        def forbidden(*a, **kw):
            raise RuntimeError('Optimization is disabled in the feasibility checker')
        gp.Model.optimize = forbidden
    except ImportError:
        gp = None
    flow_report = None
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    elif data.get('peak_day_boarding_layout') == 'full-od-class-allocation-v1' and 'rail_boarding_plan' in candidate:
        report = load_module(solver.with_name('model_constraints.py')).peak_rail_check(data, candidate)
    else:
        report = check_special(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    fields = {}
    if complete and report.get('feasibility_passed') is False:
        fields.update(feasibility_passed=False, category='constraint_violation',
                      reason=report.get('reason', 'Replayed timetable violates model constraints'))
    elif complete and report.get('reported_objective_verified') is False:
        fields.update(feasibility_passed=True, claim_verified=False, objective_verified=False,
                      objective_recomputed=report['objective_recomputed'], reason=report['reason'])
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report, **fields)
