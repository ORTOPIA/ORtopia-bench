"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

def check(pid,instance,solution,scratch):
    if not __debug__:
        return dict(passed=None,category='check_error',reason='Verification requires Python assertions')
    raw=instance.read_bytes()
    data=json.loads(raw)
    submitted=json.loads(solution.read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    if submitted.get('schema_version')=='benchmark.template.v1':
        if submitted.get('instance_sha256')!=digest or submitted.get('problem_id')!=pid or not isinstance(submitted.get('decisions'),dict):
            return dict(passed=False,reason='Invalid identity or decisions')
        submitted=submitted['decisions']
    if submitted.get('instance_sha256',digest)!=digest or submitted.get('input_sha256',digest)!=digest:
        return dict(passed=False,reason='Wrong instance')
    submitted.pop('instance_sha256',None)
    if 'objective_value' in submitted and 'objective' in submitted and submitted['objective_value']!=submitted['objective']:
        return dict(passed=False,reason='Conflicting objective fields')
    metadata={'instance_id','input_sha256','objective','objective_value','status','sense','problem_id','lower_bound','upper_bound','objective_interval'}
    if not any(k not in metadata and v is not None and v!=[] and v!={} and v!='' for k,v in submitted.items()):
        return dict(passed=False,category='format_error',reason='Supply nonempty decision variables')
    case=(data.get('metadata') or {}).get('instance_id',data.get('instance_id',data.get('case',data.get('id'))))
    if submitted.get("instance_id",case)!=case:
        return dict(passed=False,reason="Wrong case identifier")
    from shutil import copytree
    target=scratch/'archive'
    def ignore(parent,names):
        return [n for n in names if n.startswith('.') or n=='__pycache__' or (not n.endswith('.py') and not (Path(parent)/n).is_dir())]
    copytree(SOLVER/'source',target,ignore=ignore)
    if (HERE/'archive').is_dir():
        copytree(HERE/'archive',target,dirs_exist_ok=True)
    sys.path.insert(0,str(target))
    import publication_check
    if data.get('control_encoding')=='dyadic_platoon_v1' and 'stages' in submitted:
        try:
            return trajectory(data, submitted)
        except (TypeError,ValueError,ArithmeticError,LookupError) as exc:
            return dict(passed=False, category='invalid_trajectory', reason=str(exc)[:400])
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res


def trajectory(data, row):
    # The dense companion uses binary64 speeds instead of compressed 2^-24
    # increments. Preserve each value exactly and never quantize it to that grid.
    import math
    from fractions import Fraction as Q
    from statistics import NormalDist
    from verify_solution import platoon_quantities
    from gp_numeric import vec, rat, nominal, root_upper, prepare_gp, need, digest
    n,m,scale,initial,start,target,weights = platoon_quantities(data)
    R,A,B = weights
    N = data['k']
    h = Q(1,4)
    stages, trace = row['stages'], row['posterior']
    need(len(stages)==n+1 and len(trace)==n, 'Incorrect stage count')
    need(not (row.keys() & {'speed_increment_le32','positions_le64'}), 'Conflicting encodings')
    need(row['formulation']==data['formulation']['variant'], 'Wrong GP formulation')
    arx = data['arx']
    need(digest(arx['artifact'])==arx['provenance']['artifact_sha256'] and
         all(arx[x]==arx['artifact'][x] for x in ('c','b')), 'ARX mismatch')
    a,b = vec(arx['c']),vec(arx['b'])
    posterior,alpha,bound,_ = prepare_gp(data,a,b)
    safety = data['safety']
    spacing,prob = rat(safety['Delta']),rat(safety['p_def'])
    z = NormalDist().inv_cdf(float(prob))
    upper = root_upper(1/(1-prob)) if prob>Q(1,2) else Q(0)
    limits = data['bounds']
    previous = [Q(int(x),int(scale)) for x in initial]
    position = [Q(int(x),4*int(scale)) for x in start]
    history = data['initial']['velocity_history']
    hv = {e['sample_index']-N:rat(e['hv_velocity']) for e in history}
    av = {e['sample_index']-N:rat(e['last_av_velocity']) for e in history}
    current = data['initial']['current']
    base = rat(current['hv_position'])
    mu,var = float(base),0.
    exact = Q()
    def finite(v):
        return type(v) in (int,float) and math.isfinite(v)
    def close(v,x):
        return finite(v) and math.isclose(v,float(x),rel_tol=1e-12,abs_tol=1e-10)
    for t,r in enumerate(stages):
        need(r['time']==N+t, 'Incorrect stage index')
        need(all(len(r[k])==m and all(map(finite,r[k])) for k in ('v','p')),
             'Expected all speeds and positions')
        speed = list(map(Q,r['v']))
        need(all(limits['v_min']<=v<=limits['v_max'] for v in speed), 'Speed limit')
        if not t:
            need(speed==previous, 'Initial speeds')
        else:
            u=stages[t-1]['u']
            need(len(u)==m and all(map(finite,u)), 'Missing acceleration')
            need(all(Q(x)*h == v-w and limits['acc_min']<=x<=limits['acc_max']
                     for x,v,w in zip(u,speed,previous)), 'Acceleration or speed update')
            exact += R*sum(Q(x)**2 for x in u)+A*(speed[0]-Q(int(target[t-1]),int(scale)))**2
            exact += B*sum((x-y)**2 for x,y in zip(speed,speed[1:]))
        need(all(x==float(y) for x,y in zip(r['p'],position)), 'Position transition')
        need(all(x-y>=spacing for x,y in zip(position,position[1:])), 'Autonomous spacing')
        need(position[-1]-base-t*h*bound-spacing>=upper*root_upper(t*h*h*alpha),
             'Robust human spacing not certified')
        need(close(r['M'],mu) and close(r['V'],var) and
             float(position[-1])-float(spacing)-mu>=z*math.sqrt(var), 'Human spacing or moments')
        if t==n:
            break
        hv[t]=nominal(a,b,[hv[t-i] for i in range(1,5)],[av[t-i] for i in range(1,5)])
        av[t]=speed[-1]
        need(t or hv[t]==rat(current['hv_velocity']), 'Initial human speed')
        query=[float(hv[t-1]),float(av[t-1])]
        g,variance,_=posterior(query)
        observed=trace[t]
        need(close(r['h'],hv[t]) and observed['time']==N+t and observed['x']==query
             and close(observed['mu'],g) and close(observed['variance'],variance), 'GP replay')
        base+=h*hv[t]
        mu+=float(h)*(float(hv[t])+g)
        var+=float(h*h)*variance
        position=[p+h*v for p,v in zip(position,speed)]
        previous=speed
    valid = finite(row.get('objective_value')) and row['objective_value']==float(exact)
    # No claim of exact stationarity or separate lower bound certification.
    accepted = valid and row.get('status')=='feasible' and not row.get('global_optimum_proved')
    return dict(passed=accepted,feasibility_passed=True,objective_verified=valid,
                objective=float(exact),objective_exact=str(exact),optimality_passed=None,
                verification_scope='Dense control and state replay, robust spacing, GP posterior and cost',
                state_transitions_checked=2*n*m,
                reason='' if accepted else 'Claim or objective not established by trajectory replay')
