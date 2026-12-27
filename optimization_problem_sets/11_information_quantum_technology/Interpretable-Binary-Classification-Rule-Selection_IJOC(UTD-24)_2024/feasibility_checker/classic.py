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


def _normalize_feature_submission(data, candidate):
    fields = [key for key in ('rule_selection', 'decision_values', 'variables') if key in candidate]
    if not fields:
        return candidate
    if len(fields) != 1:
        raise ProtocolError('Supply one classifier decision representation.', category='format_error')
    objective = candidate.get('objective_value', candidate.get('objective'))
    try:
        if 'objective_value' in candidate or 'objective' in candidate:
            _number(objective, 'objective_value')
        if 'objective' in candidate and 'objective_value' in candidate:
            if _number(candidate['objective'], 'objective') != objective:
                raise ProtocolError('Conflicting classifier objectives.', category='format_error')
        if fields[0] != 'rule_selection':
            named = _named_values(candidate[fields[0]], fields[0])
            return dict(decision_values=named, **({'objective_value': objective} if objective is not None else {}))
        policy = candidate['rule_selection']
        if not isinstance(policy, dict) or set(policy) != {'literal_indices', 'predicted', 'clause_truth'}:
            raise ProtocolError('Incomplete rule-selection assignment.', category='format_error')
        labels, truth = (policy['predicted'], policy['clause_truth'])
        n, k = (data['observations'], len(data['K']))
        if not isinstance(labels, list) or len(labels) != n or (not isinstance(truth, list)) or (len(truth) != n) or any((not isinstance(row, list) or len(row) != k for row in truth)):
            raise ProtocolError('Invalid prediction or clause-truth axis.', category='format_error')
        for value in labels:
            _number(value, 'predicted')
        for row in truth:
            for value in row:
                _number(value, 'clause_truth')
    except CanonicalizationError as exc:
        raise ProtocolError(str(exc), category='format_error') from exc
    return candidate

def _feature_submission_report(data, candidate, report):
    pass
    detail = report.get('error')
    if not detail:
        return report
    if detail in {'Nonbinary source feature choice', 'The classifier exceeds its maximum literal count'}:
        return {'passed': False, 'violations': [detail]}
    shape_errors = {'Incomplete rule-selection assignment', 'Expected exactly two source clause slots', 'Wrong literal count, repeated literals or out-of-range feature indices', 'Invalid prediction or clause-truth axis', 'Missing or extra indexed source decisions', 'Nonfinite reported classifier objective'}
    if detail in shape_errors:
        raise ProtocolError(detail, category='format_error')
    if 'decision_values' in candidate:
        indexed = candidate['decision_values']
        missing = detail[1:-1] if detail.startswith("'") and detail.endswith("'") else ''
        if missing and missing not in indexed:
            axis = data['observations']
            parts = missing.split('_')
            bad_label = len(parts) == 3 and parts[:2] == ['y', 'hat'] and parts[2].isdigit() and (1 <= int(parts[2]) <= axis)
            bad_truth = len(parts) == 3 and parts[0] == 't' and parts[1].isdigit() and (1 <= int(parts[1]) <= axis) and (parts[2] in data['K'])
            bad_literal = len(parts) == 3 and parts[0] == 's' and (parts[1] in data['K']) and (parts[2] in data['J'])
            if bad_label or bad_truth or bad_literal:
                raise ProtocolError('Missing named decision ' + missing, category='format_error')
    return report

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
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_solve', 'function': 'solve', 'kwargs': {}}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, **alignment)
    _patch_ordered_vector_alignment()
    from field_alignment import alignment_report
    import generic_checks as generic
    if data.get('feature_selection_universe') and (not ctx['name_map']):
        candidate = _normalize_feature_submission(data, candidate)
    adjusted = False
    if (data.get('feature_selection_universe') and not ctx['name_map'] and not strict_names
            and 'decision_values' in candidate and 'y_hat_0' in candidate['decision_values']):
        # Accept zero-based observation arrays only as a whole. Feature IDs in J
        # are independent of the observation ordinals and must not be shifted.
        named = candidate['decision_values']
        n = data['observations']
        labels = {f'y_hat_{i}': f'y_hat_{i+1}' for i in range(n)}
        labels.update({f't_{i}_{k}': f't_{i+1}_{k}' for i in range(n) for k in data['K']})
        features = {f's_{k}_{j}' for j in data['J'] for k in data['K']}
        if named.keys() != features | labels.keys():
            raise ProtocolError('Incomplete or mixed zero-based observation indices')
        candidate = dict(candidate, decision_values={labels.get(k, k): v for k, v in named.items()})
        adjusted = True
        ctx.setdefault('alignment_events', []).append(dict(
            source='decision_values', variable_count=len(named), renamed_count=len(labels),
            source_format='zero_based_observations', index_offset=1, families=['t', 'y_hat']))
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
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    elif data.get('feature_selection_universe') and (not ctx['name_map']) and ('rule_selection' in candidate or 'decision_values' in candidate or 'variables' in candidate):
        report = load_module(solver.with_name('classification_model.py')).check_classifier(data, candidate)
    elif data.get('encoding') == 'pcg64_binary_rule_observations' and 'decision_values' in candidate and (not ctx['name_map']):
        report = load_module(solver.with_name('classification_model.py')).check_classifier(data, candidate)
    else:
        ctx['candidate'] = candidate
        if gp is None:
            raise ImportError('gurobipy required to inspect the original model')
        report = generic.check_generic(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    if data.get('feature_selection_universe') and (not ctx['name_map']) and ('rule_selection' in candidate or 'decision_values' in candidate):
        report = _feature_submission_report(data, candidate, report)
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, field_alignment=dict(alignment_report(ctx), index_offsets_applied=adjusted), submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report, **_checked_details(report))

class CanonicalizationError(ValueError):
    """A result cannot be unambiguously represented as a submission."""

def _number(value, path):
    try:
        valid = type(value) in (int, float) and math.isfinite(value)
    except OverflowError:
        valid = False
    if not valid:
        raise CanonicalizationError(path + ' must be a finite number, not a flag or string')
    return value

def _named_values(values, path='decision_values'):
    """Return flat complete-name records, without modifying or guessing names."""
    if isinstance(values, dict):
        if not values:
            raise CanonicalizationError(path + ' is empty')
        out = {}
        for name, value in values.items():
            if not isinstance(name, str) or not name:
                raise CanonicalizationError(path + ' requires nonempty variable names')
            out[name] = _number(value, path + '/' + name)
        return out
    if isinstance(values, list) and values:
        out = {}
        for record in values:
            if not isinstance(record, dict) or not {'name', 'value'} <= set(record):
                raise CanonicalizationError(path + ' requires named records; a bare vector has no identity')
            name = record['name']
            if not isinstance(name, str) or not name or name in out:
                raise CanonicalizationError(path + ' has an invalid or duplicate variable name')
            out[name] = _number(record['value'], path + '/' + name)
        return out
    raise CanonicalizationError(path + ' requires a nonempty variable mapping or named records')
