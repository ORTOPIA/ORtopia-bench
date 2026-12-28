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

def _service_rows(data,plan,module):
    # The train, ordered station list, departure and visit times are all
    # submitted decisions. Replay only the deterministic OD and FIFO state.
    import numpy as np
    z=data['completed_model_data'];T=z['T0_s'];offset=z['fleet_by_side'][0]
    def same(left,right,label):
        x=np.asarray(left,float);y=np.asarray(right,float)
        if x.shape!=y.shape or not np.isfinite(x).all() or not np.allclose(x,y,atol=1.e-5,rtol=0):
            raise CandidateMismatch(label)
    def vehicle(train):
        if type(train)!=int or not 0<=train<sum(z['fleet_by_side']):raise ValueError('Invalid train identity')
        return f'0-{train}' if train<offset else f'1-{train-offset}'
    jobs=[];records={};endpoints=[]
    if not all(len(plan[name])==2 for name in ('services','train_ids','eta_s')):
        raise ValueError('Require both directions')
    for agent,services in enumerate(plan['services']):
        same(plan['train_ids'][agent],[v['train_id'] for v in services],'Vehicle assignment aliases')
        same(plan['eta_s'][agent],[v['eta_s'] for v in services],'Timetable aliases')
        for k,row in enumerate(services):
            phase={'initial':'partial','regular':'regular','loop':'loop'}[row.get('kind',row['route'])]
            path=row['route'] if 'kind' in row else row['stations']
            times=row['times_s'] if 'kind' in row else row['tau_s']
            if row['direction']!=agent or row['k']!=k or len(path)!=len(times) or not path:
                raise ValueError('Incomplete service trajectory')
            eta=row['eta_s']
            last=services[k-1]['eta_s'] if k else T-100
            if k or row.get('headway_s') is not None:
                # Legacy public service tables measure the first interval
                # from the disruption time, not from the last normal train.
                same(row['headway_s'],eta-(last if k else T),'Departure interval')
            if 'headways_s' in plan:same(plan['headways_s'][agent][k],row['headway_s'],'Headway aliases')
            job=dict(id=len(jobs),agent=agent,phase=phase,vehicle=vehicle(row['train_id']),path=path,
                     times=times,eta=eta,headway=eta-last,origin=times[0],previous_eta=last)
            if phase=='partial':job['initial_index']=k
            if phase!='regular':
                job['turn_interval']=[eta-z['turn_s']-z['dwell_s'],eta-z['dwell_s']]
            records[job['id']]=row;jobs.append(job)
        endpoints.append(jobs[-1])
    ready={f'{r}-{index}':T-stagger for r in (0,1)
           for index,stagger in enumerate(z['depot_initial_stagger_s'][r],z['initial_disrupted_counts'][r])}
    for j in sorted(jobs,key=lambda j:(j['phase']!='partial',j['times'][0],j['agent'],j['eta'])):
        if j['phase']!='partial':j['ready']=ready[j['vehicle']]
        target=0 if j['path'][-1]==0 else 1
        ready[j['vehicle']]=j['times'][-1]+z['depot_shunt_s'][target]
    base_jobs=module.baseline(data);baseline=module.evaluate(data,base_jobs,normal=True)
    original={(j['agent'],j['eta']):j for j in base_jobs}
    res=module.evaluate(data,jobs,details=True)
    queues=np.array(z['initial_queues'],float)
    loads={j['id']:[] for j in jobs}
    for event in res['events']:
        queues[event['direction'],event['station']]=event['left_queue']
        loads[event['job']].append(sum(event['load']))
    for j in jobs:
        row=records[j['id']];counts=loads[j['id']]
        if 'loads' in row:same(row['loads'],counts,'Service OD load')
        if 'arc_loads' in row:
            same(row['arc_loads'],[q for q,u,v in zip(counts,j['path'],j['path'][1:]) if u!=v],'Segment OD load')
    same(plan['final_queues'],queues,'Final OD queue')
    if 'recovery_eta_s' in plan:same(plan['recovery_eta_s'],[j['eta'] for j in endpoints],'Terminal service')
    if 'recovery_indices' in plan:
        same(plan['recovery_indices'],[z['baseline_eta_s'][j['agent']].index(j['eta']) for j in endpoints],'Baseline index')
    if 'waiting_cost' in plan:same(plan['waiting_cost'],res['waiting_cost'],'Passenger wait cost')
    if 'operating_cost' in plan:same(plan['operating_cost'],res['energy_cost']+res['nonenergy_cost'],'Operating cost')
    res['jobs']=jobs
    res['termination']=[dict(agent=r,job=j['id'],eta=j['eta'],
        baseline_left=baseline['left'][original[r,j['eta']]['id']],actual_left=res['left'][j['id']])
        for r,j in enumerate(endpoints)]
    return res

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
        module = load(solver)
        module._active_deadline = math.inf
        sol = result['solution']
        if 'jobs' not in sol and 'services' in sol:
            sol=_service_rows(data,sol,module)
        report = module.check_complete(data, sol['jobs'], sol, module.baseline, module.evaluate, module.validate)
        if report.get('passed') is True:
            # A conflicting score does not invalidate a verified rail schedule.
            try:
                _equal(result.get('objective_value'), sol['reward'], 'top-level objective',
                       mismatch=CandidateMismatch)
            except CandidateMismatch as exc:
                return dict(passed=False, objective_mismatch=True, violation=str(exc),
                            problem_id=pid, details=report, optimization_executed=False)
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
    ctx = dict(problem_id=pid, instance_id=iid, problem_root=pr, solver_path=solver, instance_path=instance, result_path=result_path, data=data, candidate=candidate, pair_spec={'adapter': {'kind': 'import_function', 'function': 'solve'}}, scratch=scratch, load_module=load_module, read_json=read_json, require_hash=require_hash, arbitrary_instance=True, export_values=False, name_map={}, strict_names=True)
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
    elif data.get('rail_recovery_layout') == 'one-outage-fleet-and-od-v1' and (not ctx['name_map']):
        report = load_module(solver.with_name('connected_rail.py')).rail_check(data, candidate)
        if report.get('error') in ('Invalid rail schedule encoding', 'Incomplete sizes for train and OD coordinates', 'Rail coordinates exceed the finite event topology', 'Incomplete rail decision coordinates or trailing data', 'Nonfinite OD queue state', 'Incomplete reachable OD state axis'):
            pass
            raise ProtocolError(report['error'], category='format_error')
    else:
        report = check_special(ctx)
    if not isinstance(report, dict) or type(report.get('passed')) is not bool:
        raise ValueError('The checker must return a boolean feasibility decision')
    complete = not incomplete_report(report)
    verdict = dict(problem_id=pid, instance_id=iid, passed=report['passed'], state=('feasible' if report['passed'] else 'rejected') if complete else 'check_error', check_completed=complete, optimization_executed=False, submission_identity=identity, elapsed_seconds=time.monotonic() - start, details=report)
    details = report.get('details')
    if report.get('objective_mismatch'):
        verdict.update(category='incorrect_evaluation', reason=report['violation'],
                       feasibility_passed=True, objective_verified=False)
    if complete and not report['passed'] and isinstance(details, dict) and details.get('category') == 'constraint_violation':
        verdict.update(category='constraint_violation', reason=details['errors'][0])
    return verdict
