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

def _compact_trips(data, raw, verifier):
    """Expand travel and charging times, without choosing stops, jobs or times."""
    plans = raw.get("plans")
    if isinstance(plans,dict) and plans and all(isinstance(v,dict) and set(v)=={'trips'}
                                               and isinstance(v['trips'],list) for v in plans.values()):
        plans={vid:v['trips'] for vid,v in plans.items()}
    if not isinstance(plans,dict) or not plans or not all(isinstance(v,list) for v in plans.values()):
        return raw
    vehicles = {v["id"]:v for v in data["vehicles"]}
    if set(plans) != set(vehicles):
        raise ValueError("Vehicle identifiers do not cover fleet")
    demands = {q["id"]:q for q in data["transport_demands"]}
    roads = {(e["from"],e["to"]):e for e in data["edges"]}
    rate = data["charging_parameters"]["charging_rate_per_time_unit"]
    decoded = {}
    for key, routes in plans.items():
        energy = vehicles[key]["initial_energy"]
        trips, events = [], []
        def append(event):
            if events and events[-1]["end"] < event["start"]:
                events.append(dict(kind="wait",node=event.get("node",event.get("from")),
                                   start=events[-1]["end"],end=event["start"]))
            events.append(event)
        for t,row in enumerate(routes):
            path, job, departures = row["path"],row["demand_id"],row["departures"]
            if (len(path) != len(departures)+1 or not departures or
                row.get("departure_times",departures) != departures or row.get("charges",[]) != [] or
                row.get("loaded") != int(job is not None)):
                raise ValueError("Ambiguous trip times, load flag or charging representation")
            if job is not None and (job not in demands or demands[job]["quantity"] != 1):
                raise ValueError("Demand requires explicit unit ID")
            charge = row.get("charging",{})
            if not isinstance(charge,dict) or not set(charge)<=set(path[1:]) or len(set(path))!=len(path):
                raise ValueError("Invalid charge locations or repeated stop")
            arrived, bits = [], dict.fromkeys(path,0)
            for key_soc in ('departure_energy','arrival_energy'):
                if key_soc in row and (not isinstance(row[key_soc],list) or len(row[key_soc])!=len(departures)):
                    raise ValueError("Invalid energy coordinates")
            for index,(a,b,start) in enumerate(zip(path,path[1:],departures)):
                edge = roads[a,b]
                end = start + edge["travel_time"]
                use = edge["energy_consumption_empty" if job is None else "energy_consumption_loaded"]
                for key_soc,expected in (('departure_energy',energy),('arrival_energy',energy-use)):
                    if key_soc in row:
                        value=row[key_soc][index]
                        if type(value) not in (int,float) or not abs(value-expected)<=1.e-8:
                            raise ValueError("Reported vehicle energy disagrees with the submitted route")
                append({"kind":"travel","from":a,"to":b,"start":start,"end":end,"trip":t,
                        "loaded":job is not None,"energy_before":energy,"energy_after":energy-use})
                energy -= use
                arrived.append(end-1)
                if b in charge:
                    lo,hi = charge[b]
                    if type(lo) is not int or type(hi) is not int or not 0 <= lo < hi <= data["time_horizon"]:
                        raise ValueError("Invalid charge interval")
                    bits[b] = (1<<hi)-(1<<lo)
                    delta = rate*(hi-lo)
                    append(dict(kind="charge",node=b,start=lo,end=hi,trip=t,energy_before=energy,energy_after=energy+delta))
                    energy += delta
            if (row.get("arrival_time",arrived[-1]) != arrived[-1] or row.get("arrivals",arrived)!=arrived or
                    row.get("charging_grid",bits) != bits):
                raise ValueError("Charging bitmap or arrival disagrees with trip times")
            trips.append(dict(path=path,trip=t,job=None if job is None else str(job)+"_1",
                              departure_period=departures[0],arrival_period=arrived[-1]))
        decoded[key]=dict(vehicle=key,unused=not trips,events=events,trips=trips)
    if data.get("charging_grid_encoding"):
        verifier.charging_decisions(data,decoded,store=True)
    return dict(raw,plans=decoded)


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
        verifier = load(solver)
        result = _compact_trips(data,result,verifier)
        report = verifier.validate(data, result)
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
    else:
        report = check_special(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
