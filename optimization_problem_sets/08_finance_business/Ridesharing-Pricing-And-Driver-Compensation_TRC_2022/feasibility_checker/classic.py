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
        report = sibling('model_constraints.py').check_solution(data['model_data'], result['policy_action_index'], result['value_function'], result['objective_value'])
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
    # Historical encoding
    if "policy_action_index" in candidate and "value_function" not in candidate:
        d=data["model_data"]
        V={"terminal":0.0}
        for state in sorted(d["states"],key=lambda x:-x["time"]):
            key=state["id"]
            if key=="terminal":
                continue
            rows=d["transition_reward"][key]
            action=candidate["policy_action_index"][key]
            if type(action)!=int or not 0<=action<len(rows):
                raise ProtocolError("Invalid action index")
            row=rows[action]
            V[key]=row["reward"]+d["gamma"]*sum(t["probability"]*V[t["state"]] for t in row["next"])
        candidate["value_function"]=V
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
    if data.get('model_variant') == 'coupled_extension' and 'shared_premium_reserve' in data:
        helper = load_module(solver.with_name('rideshare_budget.py'), 'rideshare_budget')
        policy = candidate.get('policy_action_index')
        if data['shared_premium_reserve'].get('accounting') == 'individual-premium-trip-v2' or (isinstance(policy, dict) and any((isinstance(row, (list, dict)) for row in policy.values()))):
            randomized = load_module(WORK / 'rideshare_randomized.py', 'rideshare_randomized')
            flow_report = randomized.check_probabilities(data, candidate, helper.arrays)
        else:
            flow_report = helper.check_submission(data, candidate, ctx)
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    else:
        policy_checker = load_module(solver.with_name('model_constraints.py'))
        report = policy_checker.check_solution(data['model_data'], candidate['policy_action_index'], candidate['value_function'], candidate['objective_value'], require_optimality=False)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
