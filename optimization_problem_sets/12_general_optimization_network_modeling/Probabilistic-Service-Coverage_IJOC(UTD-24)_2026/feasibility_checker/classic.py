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

def check_sparse_submission(pid, helper, data, candidate, ctx):
    """Read the source model's one-dimensional variables without allocating a name per coordinate."""
    from field_alignment import AlignmentError, _leaves, _pointer, _signature, _compatible
    import math
    import re
    import numpy as np
    keys = [field for field in ('decision_values', 'primal_values') if field in candidate]
    if len(keys) > 1:
        raise AlignmentError('Submit one flat decision representation.')
    if not keys:
        if 'variables' not in candidate:
            raise AlignmentError('Supply native variables or all ordered or named decision_values.')
        return helper.check_canonical(data, candidate)
    source = keys[0]
    values = candidate[source]
    lift = None
    groups = {}
    lift = []
    for row in data['required_components_by_scenario']:
        key = tuple(sorted(row))
        lift.append(groups.setdefault(key, len(groups)))
    sizes = {'x': data['n'], 'v': data['m'], 'z_group': len(groups)}
    del groups
    total = sum(sizes.values())
    start = {}
    count = 0
    for name, size in sizes.items():
        start[name] = count
        count += size
    aligned = np.full(total, np.nan)
    changes = []
    rename_count = 0
    fmt = 'named_variables'

    def place(offset, value):
        if type(value) not in (int, float) or not math.isfinite(value):
            raise AlignmentError('Every decision must be a finite number.', source=source)
        if offset < 0 or offset >= total or (not np.isnan(aligned[offset])):
            raise AlignmentError('Repeated or out-of-range decision index.', source=source, index=offset)
        aligned[offset] = value
    if isinstance(values, list) and len(values) != total:
        raise AlignmentError('Expected exactly one value per native variable.', expected_count=total, supplied_count=len(values))
    if isinstance(values, list) and all((type(value) in (int, float) for value in values)):
        aligned = np.asarray(values, dtype=float)
        fmt = 'ordered_numeric_vector'
    elif isinstance(values, list) and all((isinstance(value, dict) and 'index' in value and ('value' in value) for value in values)):
        for value in values:
            if type(value['index']) is not int:
                raise AlignmentError('Model indices must be exact integers.')
            place(value['index'], value['value'])
        fmt = 'indexed_variable_records'
    else:
        if isinstance(values, dict):
            leaves = _leaves(values)
        elif isinstance(values, list) and all((isinstance(value, dict) and isinstance(value.get('name'), str) and ('value' in value) for value in values)):
            leaves = (((value['name'],), value['value']) for value in values)
            fmt = 'named_variable_records'
        else:
            raise AlignmentError('Unrecognized variable representation.', source=source)
        strict = ctx['strict_names']
        from field_alignment import variable_rules
        rules = variable_rules(ctx)
        family = '|'.join((re.escape(name) for name in sizes))
        canonical = re.compile(f'({family})\\[(0|[1-9][0-9]*)\\]')
        syntax = re.compile(f'({family})_(0|[1-9][0-9]*)')

        def target(label, allow_aliases):
            match = canonical.fullmatch(label)
            if not match and allow_aliases:
                match = syntax.fullmatch(_signature(label))
                if match and (not _compatible(label, f'{match[1]}[{match[2]}]')):
                    return None
            if not match or len(match[2]) > 18:
                return None
            name, index = (match[1], int(match[2]))
            return (name, index) if index < sizes[name] else None
        for path, value in leaves:
            label = path[0] if len(path) == 1 else _pointer(path)
            explicit = {k for k in (label, path[-1]) if k in rules}
            if explicit:
                coordinates = {target(rules[k], False) for k in explicit}
                ctx.setdefault('used_variable_rules', set()).update(explicit)
                rule = 'explicit_variable_map'
            else:
                coordinates = {target(path[-1], not strict)}
                if not strict and len(path) >= 2:
                    coordinates.add(target(f'{path[-2]}[{path[-1]}]', True))
                coordinates.discard(None)
                rule = 'format_alias'
            if len(coordinates) != 1 or None in coordinates:
                raise AlignmentError('Unknown or ambiguous variable coordinate.', source=label)
            name, index = coordinates.pop()
            place(start[name] + index, value)
            canonical_name = f'{name}[{index}]'
            if label != canonical_name:
                rename_count += 1
                if len(changes) < 100:
                    changes.append(dict(source=label, target=canonical_name, rule=rule))
    if not np.isfinite(aligned).all():
        raise AlignmentError('One or more native variable values are missing or nonfinite.', source=source)
    ctx.setdefault('alignment_events', []).append(dict(source=source, variable_count=total, renamed_count=rename_count, mappings=changes, mappings_truncated=rename_count > 100, source_format=fmt))
    native = {name: aligned[offset:offset + sizes[name]] for name, offset in start.items()}
    native['z_groups'] = native.pop('z_group')
    native['group_order'] = 'first_appearance_in_input'
    if 'variables' in candidate:
        original = candidate['variables']
        report = helper.check_canonical(data, candidate)
        if not report['passed']:
            return report
        if not all((np.array_equal(original[name], native[name]) for name in ('x', 'v'))):
            raise AlignmentError('The two submitted decision representations disagree.')
        if 'z' in original:
            agrees = np.array_equal(original['z'], native['z_groups'][lift])
        elif original.get('group_order') == 'first_appearance_in_input':
            agrees = np.array_equal(original['z_groups'], native['z_groups'])
        else:
            expected = {}
            for row, group in zip(data['required_components_by_scenario'], lift):
                expected[tuple(sorted(row))] = native['z_groups'][group]
            agrees = all((value == expected[tuple(sorted(row['required_components'])) if 'required_components' in row else tuple((i for i, v in enumerate(row['pattern']) if v))] for row, value in zip(original['scenario_groups'], original['z_groups'])))
        if not agrees:
            raise AlignmentError('The two submitted decision representations disagree.')
    normalized = dict(candidate, variables=native)
    normalized.pop(source)
    result = helper.check_canonical(data, normalized)
    if result['passed'] and ctx['export_values']:
        normalized['variables'] = {name: value.tolist() if isinstance(value, np.ndarray) else value for name, value in native.items()}
        ctx['exported_candidate'] = normalized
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
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_function', 'function': 'solve'}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, **alignment)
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
    if 'action_indices_by_component' in data:
        helper = load_module(solver.with_name('chance_cover_check.py'), 'chance_cover_check')
        flow_report = check_sparse_submission(pid, helper, data, candidate, ctx)
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    else:
        core = load_module(solver)
        instance = core.validate_instance(data)
        checker = load_module(solver.with_name('selected_model_check.py'))
        report = checker.check_cover(instance, candidate['variables'], candidate['objective_value'])
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, field_alignment=alignment_report(ctx), submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
