"""Feasibility checks for P0041, derived from tools/check_feasibility.py."""
from __future__ import annotations
import copy, gzip, hashlib, importlib.util, json, math, os, pathlib, re, sys, time
from pathlib import Path
WORK=Path(__file__).resolve().parent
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

def check_readable_values(pid, data, candidate):
    if 'decision_values' not in candidate or 'variables' not in candidate:
        return candidate
    canonical = candidate['decision_values']
    readable = candidate['variables']
    mapped = {}
    arcs = {}
    for name, value in canonical.items():
        match = re.fullmatch('x([012])\\[(\\d+),(\\d+),(\\d+)\\]', name)
        if match:
            family, vehicle, tail, head = map(int, match.groups())
            arcs[family, vehicle, tail, head] = value
    vehicles = sorted({k for family, k, i, j in arcs})
    last = max((j for family, k, i, j in arcs))
    expected = {'truck_routes': {}, 'drone_routes': {}, 'customer_assignments': {}, 'num_vehicles_used': sum((arcs[0, k, 0, last] < 0.5 for k in vehicles))}
    for vehicle in vehicles:
        for field, families in [('truck_routes', (0, 1)), ('drone_routes', (2,))]:
            adjacency = {i: j for (family, k, i, j), v in arcs.items() if k == vehicle and family in families and (v > 0.5)}
            if adjacency:
                route = [0]
                while route[-1] in adjacency and len(route) <= last + 1:
                    route.append(adjacency[route[-1]])
                if route != [0, last]:
                    expected[field][str(vehicle)] = route
        assignments = {}
        for node in range(1, last):
            if canonical[f'z1[{vehicle},{node}]'] > 0.5:
                assignments[str(node)] = 'truck'
            elif canonical[f'z2[{vehicle},{node}]'] > 0.5:
                assignments[str(node)] = 'drone'
        if assignments:
            expected['customer_assignments'][str(vehicle)] = assignments
    if readable != expected:
        raise ValueError('Readable routes and assignments differ from the submitted model decisions')
    for name, value in mapped.items():
        if name not in canonical or not isinstance(value, (int, float)) or (not math.isfinite(value)) or (abs(value - canonical[name]) > 1e-05):
            raise ValueError('Candidate decision representations disagree for ' + name)
    candidate = dict(candidate)
    candidate.pop('variables')
    return candidate
class ProtocolError(ValueError):
    """A submission was not identified/decoded; no feasibility conclusion."""

    def __init__(self, message, *, category='format_error', **details):
        super().__init__(message)
        self.category = category
        self.message = message
        self.details = details

    def as_dict(self):
        return {'state': self.category, 'passed': False, 'check_completed': False, 'error': self.message, 'details': copy.deepcopy(self.details)}

def _fail(message, **details):
    raise ProtocolError(message, **details)

def _number(value):
    if type(value) not in (int, float):
        return False
    try:
        return math.isfinite(value)
    except OverflowError:
        return False

def _json_value(value, path='$', *, category='format_error'):
    if value is None or type(value) in (bool, str):
        return
    if type(value) in (int, float):
        if not _number(value):
            _fail('JSON numbers must be finite and representable.', category=category, path=path)
        return
    if type(value) is list:
        for i, item in enumerate(value):
            _json_value(item, f'{path}[{i}]', category=category)
        return
    if type(value) is dict and all((type(key) is str for key in value)):
        for key, item in value.items():
            _json_value(item, f'{path}/{key}', category=category)
        return
    _fail('Expected an ordinary JSON value with string object keys.', category=category, path=path)

def _canonical(value):
    _json_value(value)
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')

def _validate_native(schema, value, path='decisions', _enum_cache=None):
    if _enum_cache is None:
        _enum_cache = {}
    kind = schema['kind']
    scalar = {'number': _number(value), 'integer': type(value) is int and _number(value), 'string': type(value) is str, 'boolean': type(value) is bool, 'null': value is None}
    if kind in scalar:
        if not scalar[kind]:
            _fail('Decision value has the wrong type or is unfilled.', path=path, expected=kind)
    elif kind == 'json':
        _json_value(value, path)
    elif kind == 'enum':
        domain = _enum_cache.get(id(schema))
        if domain is None:
            domain = {_canonical(item) for item in schema['values']}
            _enum_cache[id(schema)] = domain
        if _canonical(value) not in domain:
            _fail("Decision is outside the schema's identity domain.", path=path)
    elif kind == 'any_of':
        for choice in schema['choices']:
            try:
                _validate_native(choice, value, path, _enum_cache)
                return
            except ProtocolError:
                pass
        _fail('Decision matches none of the supported structures.', path=path)
    elif kind in ('object', 'map'):
        if type(value) is not dict or any((type(k) is not str for k in value)):
            _fail('Expected a decision object.', path=path)
        if kind == 'map':
            if 'key_enum' in schema and (not set(value) <= set(schema['key_enum'])):
                _fail('Unknown entity ID in decision map.', path=path, unknown=sorted(set(value) - set(schema['key_enum'])))
            for key, item in value.items():
                _validate_native(schema['values'], item, path + '/' + key, _enum_cache)
        else:
            props = schema['properties']
            missing = set(schema.get('required', list(props))) - set(value)
            if missing:
                _fail('Missing decision fields.', path=path, missing=sorted(missing))
            extra = schema.get('additional_properties', False)
            unknown = set(value) - set(props)
            if unknown and extra is False:
                _fail('Unknown decision fields.', path=path, unknown=sorted(unknown))
            for key, item in value.items():
                child = props.get(key, extra)
                if child is True:
                    _json_value(item, path + '/' + key)
                else:
                    _validate_native(child, item, path + '/' + key, _enum_cache)
    elif kind == 'tuple':
        if type(value) is not list or len(value) != len(schema['items']):
            _fail('Decision tuple has the wrong shape.', path=path, expected_count=len(schema['items']))
        for i, (item_schema, item) in enumerate(zip(schema['items'], value)):
            _validate_native(item_schema, item, f'{path}[{i}]', _enum_cache)
    elif kind == 'array':
        if type(value) is not list:
            _fail('Expected an ordered decision array.', path=path)
        if len(value) < schema.get('min_items', 0) or len(value) > schema.get('max_items', float('inf')):
            _fail('Decision array has the wrong length.', path=path, supplied_count=len(value))
        identities = set()
        for i, item in enumerate(value):
            _validate_native(schema['items'], item, f'{path}[{i}]', _enum_cache)
            if 'unique_by' in schema:
                keys = schema['unique_by']
                keys = [keys] if type(keys) is str else keys
                valid_object = type(item) is dict and all((type(key) is str and key in item for key in keys))
                valid_tuple = type(item) is list and all((type(key) is int and 0 <= key < len(item) for key in keys))
                if not (valid_object or valid_tuple):
                    _fail('Missing decision record identity.', path=f'{path}[{i}]', fields=keys)
                identity = _canonical([item[key] for key in keys])
                if identity in identities:
                    _fail('Duplicate decision record identity.', path=path, fields=keys)
                identities.add(identity)
def schema(data, values):
    return {'kind': 'object', 'properties': {'parcel_plan': {'kind': 'object', 'properties': {'x0': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'integer'}, 'min_items': 2, 'max_items': 2}, 'max_items': 593}, 'min_items': 3, 'max_items': 3}, 'x1': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'integer'}, 'min_items': 2, 'max_items': 2}, 'max_items': 593}, 'min_items': 3, 'max_items': 3}, 'x2': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'integer'}, 'min_items': 2, 'max_items': 2}, 'max_items': 593}, 'min_items': 3, 'max_items': 3}, 'arc_states': {'kind': 'enum', 'values': ['source_equalities']}, 'z1': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'enum', 'values': [0, 1, 0.0, 1.0]}, 'min_items': 592, 'max_items': 592}, 'min_items': 3, 'max_items': 3}, 'z2': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'enum', 'values': [0, 1, 0.0, 1.0]}, 'min_items': 592, 'max_items': 592}, 'min_items': 3, 'max_items': 3}, 'tind': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'enum', 'values': [0, 1, 0.0, 1.0]}, 'min_items': 592, 'max_items': 592}, 'min_items': 3, 'max_items': 3}, 'thov': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 592, 'max_items': 592}, 'min_items': 3, 'max_items': 3}, 'lmtz': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 592, 'max_items': 592}, 'min_items': 3, 'max_items': 3}, 'thz1': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 592, 'max_items': 592}, 'min_items': 3, 'max_items': 3}, 's1': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 's1p': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 's2': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 's2p': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 'enode': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 'wpay': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 'wdpay': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}, 'vload': {'kind': 'array', 'items': {'kind': 'array', 'items': {'kind': 'number'}, 'min_items': 594, 'max_items': 594}, 'min_items': 3, 'max_items': 3}}, 'required': ['x0', 'x1', 'x2', 'arc_states', 'z1', 'z2', 'tind', 'thov', 'lmtz', 'thz1', 's1', 's1p', 's2', 's2p', 'enode', 'wpay', 'wdpay', 'vload'], 'additional_properties': False}, 'objective_value': {'kind': 'number'}}, 'required': ['parcel_plan', 'objective_value'], 'additional_properties': False} if 'parcel_plan' in values else None

def decode(pid, instance, data, candidate):
    if not isinstance(candidate, dict):
        raise ProtocolError('Expected a JSON object')
    if 'instance_sha256' in candidate and candidate['instance_sha256'] != sha(instance):
        raise ProtocolError('Submitted input identity mismatch', category='input_mismatch')
    if 'problem_id' in candidate and candidate['problem_id'] != pid:
        raise ProtocolError('Wrong problem', category='input_mismatch')
    if 'schema_version' not in candidate and 'contract_sha256' not in candidate:
        return (candidate, {'submission_format': 'legacy', 'identity_checked': False})
    required = {'schema_version', 'problem_id', 'instance_sha256', 'decisions'}
    if candidate.get('schema_version') != 'benchmark.template.v1' or not required <= candidate.keys() <= required | {'instructions'}:
        raise ProtocolError('Expected a completed benchmark.template.v1 submission')
    actual = sha(instance)
    if candidate['problem_id'] != pid or candidate['instance_sha256'] != actual:
        raise ProtocolError('Submission belongs to another instance or problem', category='input_mismatch')
    values = candidate['decisions']
    if type(values) is not dict or not values:
        raise ProtocolError('Expected a nonempty decision object')
    _json_value(values)
    desc = schema(data, values)
    representation = 'native_decisions'
    if desc is not None:
        _validate_native(desc, values)
    else:
        representation = 'model_records'
        if any((type(name) is not str or not name or (not _number(v)) for name, v in values.items())):
            raise ProtocolError('Each named variable requires a finite numeric value')
        values = {'decision_values': values}
    return (values, dict(submission_format='benchmark.template.v1', identity_checked=True, problem_id=pid, instance_sha256=actual, representation=representation, physical_decisions_changed=False))
def check(pid, instance, solution, scratch, *, name_map=None, strict_names=False, verify_fixed=False):
    start = time.monotonic()
    pr = WORK.parent
    iid = instance.parent.name
    result_path = solution
    from field_alignment import alignment_options
    candidate, alignment = alignment_options(read_json(solution), name_map, strict_names)
    alignment['verify_fixed'] = verify_fixed
    data = read_json(instance)
    candidate, identity = decode(pid, instance, data, candidate)
    solver = pr / 'solver_code/solver_repaired.py'
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_function', 'function': 'solve'}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, **alignment)
    _patch_ordered_vector_alignment()
    from field_alignment import alignment_report
    import generic_checks as generic
    candidate = check_readable_values(pid, data, candidate)
    ctx['candidate'] = candidate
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
    if flow_report is not None:
        report = flow_report
    elif not data.get('ground_consignments') and candidate.get('decision_values'):
        from direct_rows import replay
        report = replay(ctx)
    elif data.get('ground_consignments') and ('parcel_plan' in candidate or 'decision_values' in candidate or 'variables' in candidate) and (not ctx['name_map']):
        report = load_module(solver.with_name('ground_consignments.py')).consign_check(data, candidate)
    else:
        if gp is None:
            raise ImportError('gurobipy is required for this model')
        report = generic.check_generic(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, field_alignment=alignment_report(ctx), submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
