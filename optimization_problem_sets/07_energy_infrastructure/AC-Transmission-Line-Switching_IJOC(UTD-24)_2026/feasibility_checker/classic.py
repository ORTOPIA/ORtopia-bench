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

def normalize_indexed_export(pid, data, candidate):
    """Recognize complete alternative index conventions before native feasibility checks."""
    pass
    fields = [key for key in ('variables', 'decisions', 'decision_values') if key in candidate]
    if len(fields) != 1 or not isinstance(candidate[fields[0]], dict):
        return candidate
    field = fields[0]
    values = candidate[field]
    groups = {}
    for name in values:
        if name.startswith(('lambda_c_', 'lambda_s_')):
            prefix, _, index = name.rpartition('_')
            groups.setdefault(prefix, set()).add(index)
    if not any(('8' in indices for indices in groups.values())):
        return candidate
    first = {str(i) for i in range(1, 9)}
    if any((indices != first for indices in groups.values())):
        raise ProtocolError('Incomplete or mixed one-based network vertex convention')

    def canonical(name):
        prefix, _, index = name.rpartition('_')
        return prefix + '_' + str(int(index) - 1) if prefix in groups else name
    normalized = {canonical(name): value for name, value in values.items()}
    if len(normalized) != len(values):
        raise ProtocolError('Two submitted variables refer to one native coordinate')
    return {**candidate, field: normalized}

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
    solver = pr / 'solver_code/solver_repaired.py'
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_function', 'function': 'solve'}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, **alignment)
    _patch_ordered_vector_alignment()
    from field_alignment import alignment_report
    import generic_checks as generic
    candidate = normalize_indexed_export(pid, data, candidate)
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
    if data.get('network_family') == 'switchable_feeder_with_individual_plants' and (not ctx['name_map']):
        value_fields = ('decision_values', 'decisions', 'variables', 'primal_values', 'all_variable_values')
        declared = [k for k in value_fields if k in candidate]
        formats = ('variable_names', 'values', 'full_native_audit')
        if len(declared) == 1 and (not any((k in candidate for k in formats))):
            values = candidate[declared[0]]
            if isinstance(values, dict) and all((type(v) in (int, float) and math.isfinite(v) for v in values.values())):
                try:
                    submitted = dict(candidate, decision_values=values)
                    flow_report = load_module(solver).check_grid26(data, submitted)
                    for objective_key in ('objective', 'objective_value'):
                        if objective_key in candidate:
                            objective = candidate[objective_key]
                            if type(objective) not in (int, float) or not abs(objective - flow_report['objective']) <= 1e-05:
                                flow_report = dict(passed=False, violation='reported objective differs from the decision values')
                                break
                except KeyError:
                    flow_report = None
                except (TypeError, ValueError) as exc:
                    flow_report = dict(passed=False, violation=str(exc))
    if flow_report is not None:
        report = flow_report
    else:
        ctx['candidate'] = candidate
        if gp is None:
            raise ImportError('gurobipy required to inspect the original model')
        report = generic.check_generic(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    if report['passed']:
        computed = report.get('objective_recomputed', report.get('checks', {}).get('objective_recomputed'))
        if computed is None:
            computed = report.get('objective')
        if computed is not None:
            for key in ('objective', 'objective_value'):
                if key in candidate:
                    claim = candidate[key]
                    if type(claim) not in (int, float) or not math.isfinite(claim) or abs(claim - computed) > 1e-05:
                        report = dict(report, passed=False, violation='Reported objective differs from frozen decisions', reported_objective=claim, objective_recomputed=computed)
                        break
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, field_alignment=alignment_report(ctx), submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
