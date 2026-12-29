"""Feasibility checks for P0123, derived from tools/check_feasibility.py."""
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
            # Match a scenario by its ID before scanning the whole passenger
            # and inventory payload. JSON object field order is immaterial.
            if 'scenario' in props and 'scenario' in value:
                _validate_native(props['scenario'], value['scenario'], path + '/scenario', _enum_cache)
            for key, item in value.items():
                if key == 'scenario' and key in props:
                    continue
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
def _schema_object(properties, *, required=None, additional=False):
    return {'kind': 'object', 'properties': properties, 'required': list(properties) if required is None else required, 'additional_properties': additional}

def _schema_array(items, count=None, *, unique_by=None):
    result = {'kind': 'array', 'items': items}
    if count is not None:
        result.update(min_items=count, max_items=count)
    if unique_by is not None:
        result['unique_by'] = unique_by
    return result

def _schema_enum(values):
    return {'kind': 'enum', 'values': list(values)}

def _schema_tuple(items):
    return {'kind': 'tuple', 'items': list(items)}

def _route_native_fields(problem_id, data):
    """Input-derived routing identities, without incumbent-support restrictions.

    Return overrides for the root native object's fields.  Additional nested
    properties are preserved because original exporters include display data.
    Candidate-local cross-references remain with the original checker when
    their domain is determined by another decision rather than by the input.
    """
    number = {'kind': 'number'}
    integer = {'kind': 'integer'}
    boolean = {'kind': 'boolean'}
    local_id = {'kind': 'any_of', 'choices': [{'kind': 'integer'}, {'kind': 'string'}]}

    def enum(values):
        values = list(values)
        return _schema_enum(values) if values else {'kind': 'json'}

    def numbers(keys):
        return {key: {'kind': 'number'} for key in keys}

    def obj(properties):
        return _schema_object(properties, additional=True)

    def choice(schemas):
        return {'kind': 'any_of', 'choices': schemas} if schemas else {'kind': 'json'}
    d = data['completed_model']
    stations = int(d['stations'])
    train_ids = d['train_order_ids']
    timetable = _schema_tuple([obj({'id': enum([train_id]), 'arrival': _schema_array(number, stations), 'departure': _schema_array(number, stations)}) for train_id in train_ids])
    drt = obj({'origin': enum(range(stations)), 'destination': enum(range(stations)), **numbers(['departure', 'duration', 'formation', 'passengers'])})
    # A train may use a constant formation or a formation for each station.
    formation = choice([number, _schema_array(number, stations)])
    scenario_schemas = []
    for scenario in d['scenarios']:
        passenger_ids = [passenger['id'] for passenger in scenario['passengers']]
        assignment = obj({'passenger': enum(passenger_ids), 'mode': enum(['FLS', 'DRT']), 'service': integer, **numbers(['wait', 'ride'])})
        inventory = obj({'station': enum(range(1, stations - 1)), 'events': _schema_array(_schema_tuple([number, number]))})
        scenario_schemas.append(obj({'scenario': enum([scenario['id']]), 'drt': _schema_array(drt), 'formations': _schema_array(formation, len(train_ids)), 'assignments': _schema_array(assignment, len(passenger_ids), unique_by='passenger'), 'loads': _schema_array(_schema_array(number, max(0, stations - 1)), len(train_ids)), 'inventory': _schema_array(inventory, max(0, stations - 2), unique_by='station'), **numbers(['passenger_cost', 'operator_cost', 'objective'])}))
    return {'timetable': timetable, 'scenario_solutions': _schema_array(choice(scenario_schemas), len(d['scenarios']), unique_by='scenario'), 'objective': number}

def schema(data, values):
    properties = {name: {'kind': 'json'} for name in ('timetable', 'scenario_solutions', 'objective')}
    properties.update(_route_native_fields('P0123',data))
    for objective in ('objective','objective_value','feasible_witness_objective'):
        if objective in properties:
            properties[objective] = {'kind':'number'}
    if 'instance_id' in properties:
        properties['instance_id'] = {'kind':'string'}
    return {'kind':'object','properties':properties,'required':list(('timetable', 'scenario_solutions', 'objective')),'additional_properties':False}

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
def _finite(value):
    if isinstance(value, dict):
        return all((_finite(v) for v in value.values()))
    if isinstance(value, (list, tuple)):
        return all((_finite(v) for v in value))
    return not isinstance(value, (float, int)) or math.isfinite(value)

class CandidateMismatch(ValueError):
    """Submitted policy or trace contradicts the original replay."""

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
        report = sibling('model_constraints.py').check_solution(data, result)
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
    candidate, identity = decode(pid, instance, data, candidate)
    solver = pr / 'solver_code/solver.py'
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_solve', 'function': 'solve', 'kwargs': {}}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, strict_names=identity.get('representation') == 'model_records')
    ctx['candidate'] = candidate
    os.environ.pop('REPAIR_MIPSTART_PATH', None)
    try:
        import gurobipy as gp

        def forbidden(*a, **kw):
            raise RuntimeError('Optimization is disabled in the feasibility checker')
        gp.Model.optimize = forbidden
    except ImportError:
        gp = None
    flow_report = None
    if flow_report is not None:
        report = flow_report
    else:
        report = check_special(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
