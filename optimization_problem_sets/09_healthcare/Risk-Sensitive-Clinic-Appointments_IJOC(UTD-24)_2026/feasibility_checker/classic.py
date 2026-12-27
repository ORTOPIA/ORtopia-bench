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

def _patch_ordered_vector_alignment():
    """Accept name-free Gurobi exports without weakening named checks."""
    import field_alignment
    if getattr(field_alignment, '_ordered_vector_patch', False):
        return
    original = field_alignment.align_variable_values
    AlignmentError = field_alignment.AlignmentError

    def aligned(ctx, expected_names, values, source='decision_values'):
        if isinstance(values, list):
            if all((type(item) in (int, float) and math.isfinite(float(item)) for item in values)):
                if len(values) != len(expected_names):
                    raise AlignmentError('Ordered variable vector length does not match the rebuilt model.', source=source, expected_count=len(expected_names), supplied_count=len(values))
                ctx.setdefault('alignment_events', []).append({'source': source, 'variable_count': len(expected_names), 'renamed_count': 0, 'mappings': [], 'mappings_truncated': False, 'source_format': 'ordered_numeric_vector', 'variable_names_ignored': True})
                return list(values)
            if all((isinstance(item, dict) and 'index' in item and ('value' in item) for item in values)):
                indices = [item['index'] for item in values]
                if any((type(index) is not int for index in indices)) or sorted(indices) != list(range(len(expected_names))):
                    raise AlignmentError('Indexed variable records must cover every model index exactly once.', source=source, expected_count=len(expected_names), expected_indices=list(range(min(30, len(expected_names)))), supplied_indices=indices[:30])
                by_index = {item['index']: item['value'] for item in values}
                ordered = [by_index[i] for i in range(len(expected_names))]
                if any((type(item) not in (int, float) or not math.isfinite(float(item)) for item in ordered)):
                    raise AlignmentError('Every indexed variable value must be a finite number.', source=source)
                ctx.setdefault('alignment_events', []).append({'source': source, 'variable_count': len(expected_names), 'renamed_count': 0, 'mappings': [], 'mappings_truncated': False, 'source_format': 'indexed_variable_records', 'variable_names_ignored': True})
                return ordered
            if all((isinstance(item, dict) and 'name' in item and ('value' in item) for item in values)):
                names = [item['name'] for item in values]
                if any((type(name) is not str or not name for name in names)):
                    raise AlignmentError('Named variable records require nonempty string names.', source=source)
                if len(set(names)) != len(names):
                    raise AlignmentError('Named variable records must not repeat a variable name.', source=source)
                values = {item['name']: item['value'] for item in values}
        return original(ctx, expected_names, values, source)
    field_alignment.align_variable_values = aligned
    field_alignment._ordered_vector_patch = True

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


def _checked_details(report):
    if not report.get('objective_checked'):
        return {}
    result = dict(feasibility_passed=report['feasibility_passed'],
                  objective_recomputed=report['objective_recomputed'])
    if report.get('reported_objective_verified') is False:
        result.update(claim_verified=False, objective_verified=False,
                      reason=report['reason'], category='incorrect_objective')
    if not result['feasibility_passed']:
        result.update(category='constraint_violation')
        result.setdefault('reason', 'Decision violates model constraints; see residuals in details')
    return result


def _listed_appointments(data, candidate):
    """Keep index zero distinct from the delay thresholds for appointments 1..I-1."""
    s = candidate.get('solution')
    if not isinstance(s, dict) or not any(isinstance(s.get(k), list) for k in ('eta','gamma')):
        return None
    if set(candidate) - {'solution', 'objective', 'objective_value', 'status', 'instance_id'}:
        raise ProtocolError('Conflicting or extraneous appointment decisions')
    split = set(s) == {'x','y','eta','gamma','eta0','gamma0'}
    if not split and set(s) != {'x','y','eta','gamma'}:
        raise ProtocolError('Expected both zero-index values or two complete indexed arrays')
    def numeric(v):
        if isinstance(v, list):
            return all(numeric(item) for item in v)
        return type(v) in (int,float) and math.isfinite(v)
    if not all(numeric(v) for v in s.values()):
        raise ProtocolError('Expected finite numeric appointment decisions')
    result = dict(x=s['x'], y=s['y'])
    for family in ('eta','gamma'):
        values = s[family]
        if not isinstance(values, list) or len(values) != data['I'] - int(split):
            raise ProtocolError('Incomplete appointment array: ' + family)
        rows = [s[family + '0']] + values if split else values
        result[family] = {str(i): row for i, row in enumerate(rows)}
    return result


def check(pid, instance, solution, scratch, *, name_map=None, strict_names=False, verify_fixed=False):
    start = time.monotonic()
    pr = WORK.parent
    iid = instance.parent.name
    result_path = solution
    from field_alignment import alignment_options
    candidate, alignment = alignment_options(read_json(solution), name_map, strict_names)
    alignment['verify_fixed'] = verify_fixed
    data = read_json(instance)
    identity = dict(submission_format='legacy', identity_checked=False)
    if 'schema_version' in candidate:
        if candidate.get('schema_version') not in ('benchmark.template.v1', 'benchmark.solution.v1') or candidate.get('problem_id') != pid or candidate.get('instance_sha256') != sha(instance):
            raise ProtocolError('Wrong template or input identity')
        if candidate.keys() - {'schema_version', 'instance_sha256', 'problem_id', 'decisions', 'instructions'}:
            raise ProtocolError('Unexpected template fields')
        submitted_version = candidate['schema_version']
        values = candidate.get('decisions')
        if not isinstance(values, dict) or not values:
            raise ProtocolError('Missing decisions')
        candidate = values if any((type(v) not in (float, int) for v in values.values())) else {'decision_values': values}
        identity = dict(submission_format=submitted_version, identity_checked=True)
    if 'instance_sha256' in candidate:
        candidate = dict(candidate)
        candidate.pop('instance_sha256')
    if 'objective_value' in candidate and 'objective' not in candidate:
        candidate = dict(candidate, objective=candidate['objective_value'])
    solver = pr / 'solver_code/solver.py'
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'cli', 'arguments': ['--instance', '{instance}', '--output', '{output}', '--time-limit', '3600']}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, **alignment)
    _patch_ordered_vector_alignment()
    from field_alignment import alignment_report
    import generic_checks as generic
    ctx['candidate'] = candidate
    os.chdir(scratch)
    os.environ.pop('REPAIR_MIPSTART_PATH', None)
    try:
        import gurobipy as gp

        def forbidden(*a, **kw):
            raise RuntimeError('Optimization is disabled in the feasibility checker')
        gp.Model.optimize = forbidden
        from constraint_validation import audit_gurobi_model
        ctx['audit_model'] = audit_gurobi_model
    except ImportError:
        gp = None
    flow_report = None
    compact = _listed_appointments(data, candidate)
    if compact is not None:
        # Evaluate all original constraints before comparing the optional score.
        audit = load_module(solver.with_name('appointment_risk_check.py')).check_canonical
        proof = audit(data, {'solution': compact})
        if 'error' in proof:
            raise ProtocolError(proof['error'])
        flow_report = _check_reported_objective(candidate, proof)
    elif data['N'] >= 32 or data.get('appointment_list', {}).get('encoding') == 'individual_duration_classes_v1':
        flow_report = load_module(solver.with_name('appointment_risk_check.py'), 'appointment_risk_check').check_submission(data, candidate, ctx)
        if 'error' in flow_report:
            flow_report['violation'] = flow_report.pop('error')
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    else:
        if 'solution' in candidate:
            values = candidate['solution']
            mapped = {f'x_{i + 1}_{j + 1}': value for i, row in enumerate(values['x']) for j, value in enumerate(row)}
            mapped.update({f'y_{i + 1}': value for i, value in enumerate(values['y'])})
            mapped.update({f'eta_{i}': value for i, value in values['eta'].items()})
            mapped.update({f'gamma_{i}_{n + 1}': value for i, row in values['gamma'].items() for n, value in enumerate(row)})
            candidate = dict(candidate, decision_values=mapped)
        ctx['candidate'] = candidate
        if gp is None:
            raise ImportError('gurobipy required to inspect the original model')
        report = generic.check_generic(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, field_alignment=alignment_report(ctx), submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report, **_checked_details(report))
