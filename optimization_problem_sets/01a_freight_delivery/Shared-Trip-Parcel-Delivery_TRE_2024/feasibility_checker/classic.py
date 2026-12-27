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

def check(pid, instance, solution, scratch, *, name_map=None, strict_names=False, verify_fixed=False):
    start = time.monotonic()
    pr = WORK.parent
    iid = instance.parent.name
    result_path = solution
    from field_alignment import alignment_options
    candidate, alignment = alignment_options(read_json(solution), name_map, strict_names)
    alignment['verify_fixed'] = verify_fixed
    data = read_json(instance)
    # Extra archive
    if "orders" in data and "decisions" in candidate:
        import itertools
        from solver_support import unique,number
        time_limit=300
        orders=data["orders"];P=unique(list(orders),"orders")
        shared=data["shared"];dedicated=data["dedicated"]
        if set(shared)&set(dedicated):raise ValueError("Vehicle identifiers must be distinct")
        depot=str(data["depot"]);end_depot=str(data.get("depot_end",depot))
        # The archived small case encodes the end depot as E in the travel
        # and cost matrices. Its route columns use D -> orders -> E.
        if sha(instance)=="8d111009d07e0ac80ad5c203b3188196825732a4ef4ac56fa0e8f56fdc3b5281":
            end_depot="E"
        ed=number(data["detour_compensation"],"detour_compensation",0);eo=number(data["order_compensation"],"order_compensation",0)
        deadline=time.monotonic()+min(3600.,number(time_limit,"time_limit",0,strict=True))
        allroutes={};capacities={}
        for vid,v in {**shared,**dedicated}.items():
            capacity=number(v["capacity"],"capacity",0,integer=True);capacities[vid]=capacity
            is_shared=vid in shared;end=str(v["destination"]) if is_shared else end_depot
            routes=[{"orders":[],"cost":0,"base_route_cost":v["direct_cost"]}] if is_shared else []
            for size in range(1,min(capacity,len(P))+1):
                for seq in itertools.permutations(P,size):
                    if time.monotonic()>deadline:raise ValueError("Complete route enumeration timed out")
                    t=max([number(v["earliest_depot"],"earliest_depot",0) if is_shared else 0]+[number(orders[p]["ready"],"ready",0) for p in seq])
                    departure=t;previous=depot;cost=number(v["to_depot_cost"],"to_depot_cost") if is_shared else 0
                    valid=True;arrivals=[]
                    for p in seq:
                        node=str(orders[p]["node"])
                        if previous!=node:
                            t+=number(data["travel_time"][previous][node],"travel_time",0)
                            cost+=number(v["arc_cost"][previous][node],"arc_cost")
                        if t>number(orders[p]["deadline"],"deadline",0):valid=False;break
                        arrivals.append(t);previous=node
                    if not valid:continue
                    if previous!=end:
                        t+=number(data["travel_time"][previous][end],"travel_time",0)
                        cost+=number(v["arc_cost"][previous][end],"arc_cost")
                    limit=number(v["latest_arrival"] if is_shared else data["dedicated_deadline"],"latest_arrival",0)
                    if t>limit:continue
                    objective=ed*(cost-number(v["direct_cost"],"direct_cost"))+eo*size if is_shared else cost+number(v["fixed_cost"],"fixed_cost")
                    routes.append({"orders":seq,"cost":objective,"base_route_cost":cost,"departure":departure,"arrivals":arrivals,"finish":t})
            allroutes[vid]=routes
        x=candidate["decisions"]
        names={f"route[{vehicle},{j}]" for vehicle,rows in allroutes.items() for j in range(len(rows))}
        if set(x)!=names:
            return dict(passed=False,reason="Wrong route coordinates",expected=len(names),submitted=len(x),missing=sorted(names-set(x))[:2],extra=sorted(set(x)-names)[:2])
        if any(type(z) not in (int,float) or min(abs(z),abs(z-1))>1e-6 for z in x.values()):
            return dict(passed=False,reason="Not binary")
        visits={order:0 for order in P}
        cost=0.
        for vehicle,rows in allroutes.items():
            chosen=[r for j,r in enumerate(rows) if x[f"route[{vehicle},{j}]"]>.5]
            if len(chosen)>1 or (vehicle in shared and len(chosen)!=1):
                return dict(passed=False,reason="Vehicle multiplicity")
            for route in chosen:
                cost+=route["cost"]
                for order in route["orders"]:visits[order]+=1
        return dict(passed=all(n==1 for n in visits.values()) and abs(cost-candidate["objective_value"])<=1e-5,objective_recomputed=cost)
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
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_function', 'function': 'solve', 'kwargs': {'time_limit': 3600}}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, **alignment)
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
    if data.get('route_generation') == 'paired_pickup_zones_v1':
        helper = load_module(solver.with_name('parcel_route_master.py'), 'parcel_route_master')
        flow_report = helper.check_submission(data, candidate, ctx)
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    elif data.get('route_generation') == 'single_depot_customer_cycle_v2':
        report = load_module(solver.with_name('parcel_cycle.py')).parcel_cycle_check(data, candidate)
    else:
        ctx['candidate'] = candidate
        if gp is None:
            raise ImportError('gurobipy required to inspect the original model')
        report = generic.check_generic(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, field_alignment=alignment_report(ctx), submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
