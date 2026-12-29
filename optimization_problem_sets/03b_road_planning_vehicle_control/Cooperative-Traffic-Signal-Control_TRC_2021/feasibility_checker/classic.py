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

def _equal(a, b, name, tolerance=1e-06, mismatch=ValueError):
    if isinstance(a, dict) and isinstance(b, dict):
        if set(a) != set(b):
            raise mismatch(name + ': dictionary domain differs')
        for key in a:
            _equal(a[key], b[key], name + '/' + str(key), tolerance, mismatch)
    elif isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)):
        if len(a) != len(b):
            raise mismatch(name + ': length differs')
        for index, (x, y) in enumerate(zip(a, b)):
            _equal(x, y, name + '/' + str(index), tolerance, mismatch)
    elif isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if not math.isfinite(a) or not math.isfinite(b) or abs(a - b) > tolerance:
            raise mismatch(name + ': value differs')
    elif a != b:
        raise mismatch(name + ': value differs')

def _traffic_policy(module, data, candidate):
    """Replay every provided policy episode, without retraining Q-learning.

    Conservation and capacity are checked by the existing Environment at every
    simulated second. The caller's candidate policy generates the actions; both
    actions and observed quantities must match the supplied episode witness.
    """
    settings = data['completed_learning']
    scenarios = candidate['scenarios']
    if len(scenarios) != len(data['experimental_scenarios']):
        raise CandidateMismatch('P0364 requires every input scenario')
    from fractions import Fraction
    total_episodes = 0
    total_queue = Fraction(0)
    comparisons = ['objective_average_queue_per_agent', 'sampled_queue_sum', 'objective_denominator', 'generated_vehicles', 'completed_vehicles', 'remaining_on_network', 'remaining_at_origins', 'maximum_external_queue', 'spillback_attempts', 'network_wait_vehicle_seconds', 'external_wait_vehicle_seconds', 'all_demand_accumulated_wait_seconds_per_generated_vehicle', 'mean_wait_completed_vehicles_seconds', 'mean_travel_completed_vehicles_seconds', 'demand_sha256', 'control_steps', 'queue_trace_by_agent', 'action_trace']
    for index, (case, saved) in enumerate(zip(data['experimental_scenarios'], scenarios)):
        if saved['name'] != case['name']:
            raise CandidateMismatch('Scenario identity/order differs')
        network = module.Network(case)
        doc = saved['policy']
        for key in ('alpha', 'beta', 'gamma'):
            _equal(doc[key], settings[key], 'policy/' + key, mismatch=CandidateMismatch)
        if doc['policy_sign'] != 1 or saved['primary_sign'] != 1:
            raise CandidateMismatch('Selected policy uses positive Boltzmann sampling')
        if saved['policy_sha256'] != module.canonical_hash(doc):
            raise CandidateMismatch('Candidate policy digest differs from candidate policy')
        records = doc['policy']
        if len(records) != network.A or sorted((x['agent'] for x in records)) != list(range(network.A)):
            raise CandidateMismatch('Every agent needs one Q table')
        q_tables = [{} for _ in range(network.A)]
        for record in records:
            agent = record['agent']
            for row in record['values']:
                state = row['state_and_neighbor_action_count']
                if len(state) != (len(network.neighbors[agent]) + 1) * 6 + 1:
                    raise CandidateMismatch('Wrong Q-table state dimension')
                if any((type(x) is not int for x in state)):
                    raise CandidateMismatch('Discrete Q-table state must be integer')
                key = tuple(state)
                if key in q_tables[agent] or len(row['q']) != 2:
                    raise CandidateMismatch('Duplicate Q state or incomplete binary action values')
                q_tables[agent][key] = row['q']
        episodes = saved['episodes']
        if len(episodes) != settings['evaluation_episodes']:
            raise CandidateMismatch('All evaluation episodes required')
        reproduced = []
        for ep_index, ep in enumerate(episodes):
            seed = settings['seed'] + index * 100000 + 50000 + ep_index
            if ep['seed'] != seed or ep['policy_seed'] != seed + 700000:
                raise CandidateMismatch('Episode seeds must match supplied input')
            trace = ep['action_trace']
            if len(trace) != network.duration // network.interval:
                raise CandidateMismatch('Incomplete action trace')
            if any((len(row) != network.A or any((type(x) is not int or x not in (0, 1) for x in row)) for row in trace)):
                raise CandidateMismatch('Invalid binary action trace')
            actual = module.episode(network, q_tables, seed, seed + 700000, 1, False, dict(settings))
            if actual['validation']['passed'] is not True:
                raise ValueError('Replayed environment feasibility check failed')
            for key in comparisons:
                _equal(ep[key], actual[key], 'episode/' + key, mismatch=CandidateMismatch)
            reproduced.append(actual)
            # Sum physical queue counts before rounding the average.
            total_queue += Fraction(int(actual['sampled_queue_sum']), int(actual['objective_denominator']))
            total_episodes += 1
        summary = module.summarize(reproduced)
        for key in ('objective', 'episode_objectives', 'sample_standard_deviation'):
            _equal(saved[key], summary[key], 'scenario/' + key, mismatch=CandidateMismatch)
    objective = float(total_queue / total_episodes)
    for field in ('objective', 'objective_value'):
        if field in candidate and (type(candidate[field]) not in (float, int)
                or not math.isclose(candidate[field], objective, rel_tol=1e-12, abs_tol=1e-8)):
            raise CandidateMismatch('Declared objective differs from policy replay')
    return {'passed': True, 'objective_recomputed': objective,
            'scenarios_checked': len(scenarios), 'evaluation_episodes_checked': total_episodes, 'scope': 'Supplied policy, every recorded evaluation action, simulated state and flow domains, and empirical objective.'}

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
        report = _traffic_policy(load(solver), data, result)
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
    solver = pr / 'solver_code/solver.py'
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_function', 'function': 'solve', 'kwargs': {'time_limit': 3600}}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, strict_names=True)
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
    if 'policy_format' in candidate:
        import observation_policy
        try:
            flow_report = observation_policy.check(load_module(solver), data, candidate)
        except (KeyError, TypeError, ValueError, ArithmeticError, IndexError) as exc:
            flow_report = dict(passed=False, violation=str(exc))
    elif all((v.get('policy_layout', {}).get('encoding') == 'reachable_region_actions_v1' for v in data['experimental_scenarios'])):
        signals = load_module(solver.with_name('signal_policy_grid.py'), 'signal_policy_grid')
        flow_report = signals.check_submission(load_module(solver), sys.modules[__name__], data, candidate)
    timetable = candidate.get('decisions', candidate)
    if flow_report is not None:
        report = flow_report
    else:
        report = check_special(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    return dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
