"""Feasibility checks for P0278, derived from tools/check_feasibility.py."""
from __future__ import annotations
import copy, gzip, hashlib, importlib.util, json, math, pathlib, sys, time
from pathlib import Path
WORK=Path(__file__).resolve().parent
def sha(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open('rb') as f:
        for block in iter(lambda: f.read(4 * 1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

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
    if 'path' in details:
        message = f"{details['path']}: {message}"
    for key in ('missing', 'unknown'):
        if details.get(key):
            message += ' ' + ', '.join(map(str, details[key][:4]))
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

def _remaining_native_fields(problem_id, data, visits=False):
    """Confirmed input-derived IDs and shapes; leave physical domains to replay."""
    number = {'kind': 'number'}

    def enum(values):
        values = list(values)
        return _schema_enum(values) if values else {'kind': 'json'}

    def obj(properties):
        return _schema_object(properties, additional=True)

    def numbers(keys):
        return {key: {'kind': 'number'} for key in keys}

    d = data['model_data']
    vehicles = [record['id'] for record in d['vehicles']]
    orders = [record['id'] for record in d['orders']]
    parents = [record['id'] for record in d['parent_orders']]
    places = list(d['travel_seconds'])
    docks = list(d['dock_capacity'])
    if visits:
        event = _schema_object({'type': enum(['pickup', 'delivery']), 'order_id': enum(orders)})
        record = obj({'location': enum(docks), 'events': _schema_array(event),
                      **numbers(['dock', 'arrival_seconds', 'start_seconds', 'end_seconds'])})
        assignment = obj({'vehicle_id': enum(vehicles), 'parent_id': enum(parents),
                          **numbers(['dispatch_period', 'pickup_visit_index', 'delivery_visit_index',
                                     'pickup_seconds', 'completion_seconds'])})
    else:
        record = obj({'from': enum(places), 'pickup': enum(docks), 'delivery': enum(docks),
                      'pickup_order': _schema_array(enum(orders)), 'delivery_order': _schema_array(enum(orders)),
                      **numbers(['epoch', 'departure_seconds', 'pickup_arrival', 'pickup_service_start',
                                 'pickup_service_end', 'delivery_arrival', 'delivery_service_start',
                                 'delivery_service_end', 'pickup_dock', 'delivery_dock', 'distance_km', 'load'])})
        assignment = obj({'vehicle': enum(vehicles), **numbers(['epoch', 'completion_seconds'])})
    return {'routes': _schema_object({vehicle: _schema_array(record) for vehicle in vehicles}),
            'assignments': _schema_object({order: assignment for order in orders}),
            'parent_completion_seconds': _schema_object({parent: number for parent in parents}),
            'objective_value': number}


def schema(data, values):
    routes = values.get('routes')
    if not isinstance(routes, dict):
        raise ProtocolError('Expected a routes object')
    first = next((r[0] for r in routes.values() if isinstance(r, list) and r), None)
    visits = not isinstance(first, dict) or 'pickup_order' not in first
    return _schema_object(_remaining_native_fields('P0278', data, visits))


def decode(pid, instance, data, candidate):
    if not isinstance(candidate, dict):
        raise ProtocolError('Expected a JSON object')
    if 'instance_sha256' in candidate and candidate['instance_sha256'] != sha(instance):
        raise ProtocolError('Submitted input identity mismatch', category='input_mismatch')
    if candidate.get('problem_id', pid) != pid:
        raise ProtocolError('Wrong problem', category='input_mismatch')
    if 'contract_sha256' in candidate or candidate.get('template') is True:
        raise ProtocolError('Expected a completed P0278 submission')
    # Raw solver output may include diagnostics alongside the four native maps.
    if 'decisions' not in candidate and 'schema_version' not in candidate:
        return candidate, dict(submission_format='legacy', identity_checked='instance_sha256' in candidate)
    required = {'problem_id', 'instance_sha256', 'decisions'}
    version = candidate.get('schema_version', 'legacy_wrapped')
    if ('schema_version' in candidate and version != 'benchmark.template.v1'
            or not required <= candidate.keys() <= required | {'schema_version', 'instructions'}):
        raise ProtocolError('Expected a completed benchmark.template.v1 submission')
    values = candidate['decisions']
    if not isinstance(values, dict) or not values:
        raise ProtocolError('Expected a nonempty decision object')
    _validate_native(schema(data, values), values)
    return values, dict(submission_format=version, identity_checked=True, problem_id=pid,
                        instance_sha256=candidate['instance_sha256'], representation='native_decisions',
                        physical_decisions_changed=False)


def check(pid, instance, solution, scratch):
    start = time.monotonic()
    data = read_json(instance)
    candidate, identity = decode(pid, instance, data, read_json(solution))
    helper = load_module(WORK.parent / 'solver_code' / 'selected_model_check.py')
    report = helper.assess_plan(data, candidate)
    passed = report['passed']
    result = dict(problem_id=pid, instance_id=instance.parent.name, passed=passed,
                  state='feasible' if passed else 'rejected', check_completed=True,
                  optimization_executed=False, submission_identity=identity,
                  elapsed_seconds=time.monotonic() - start, details=report)
    if not passed:
        result.update(feasibility_passed=report['feasibility_passed'], format_passed=True,
                      reason=report['violation'], category='constraint_violation')
        if report.get('objective_verified') is False:
            result.update(category='objective_mismatch', objective_verified=False,
                          verified_objective=report['recomputed_objective'])
    return result
