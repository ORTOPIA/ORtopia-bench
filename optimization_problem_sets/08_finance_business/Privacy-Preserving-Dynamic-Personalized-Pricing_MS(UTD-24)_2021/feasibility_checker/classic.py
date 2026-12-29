"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from fractions import Fraction
from pathlib import Path
import json, sys, hashlib
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

def _vector_regret(data):
    # Exploratory prices have mean 1/2. Every verified adaptive offer is 1,
    # so the adaptive terms cancel against the oracle.
    from vector_pricing import true_demand
    rounds, extra = divmod(data['T0'], data['d'])
    probabilities = true_demand(data)
    loss = sum(Fraction(float(p)) * (rounds + (j < extra))
               for j, p in enumerate(probabilities)) / 2
    return float(loss)


def _action_records(v, c, submitted, regret):
    """Check explicit per-period prices without replacing the random tape."""
    import math

    def reject(reason):
        return dict(passed=False, feasibility_passed=None, category='format_error', reason=reason)

    rep=submitted.get('actions_replication_id')
    if type(rep) is not int or rep not in (0,1):
        return reject('Expected the first replication indexed from zero or one')
    prices=submitted['actions']
    if len(prices)!=c['T']:
        return reject('Expected one price record per period')
    stream=v.Tape(c['random_seed'],'explore',1)
    mismatch=None
    for t,row in enumerate(prices,1):
        if not isinstance(row,dict) or type(row.get('t')) is not int or row['t']!=t:
            return reject(f'Unidentified action at period {t}')
        p=row.get('p')
        if type(p) not in (int,float) or not math.isfinite(p):
            return reject(f'Expected a finite price at period {t}')
        if not 0<=p<=1:
            return dict(passed=False, feasibility_passed=False, category='constraint_violation',
                        reason=f'Price outside [0,1] at period {t}')
        if t<=c['T0']:
            required=stream.uniform_units()/v.P
            if p!=required and mismatch is None:
                mismatch=(t,p,required)
        elif p!=1:
            return dict(passed=False, feasibility_passed=False, category='constraint_violation',
                        reason=f'Price {p} differs from the required largest adaptive maximizer 1 at period {t}')
    if mismatch is not None:
        t,p,required=mismatch
        return dict(passed=False, feasibility_passed=None, category='input_mismatch',
                    objective_verified=False, replication_statistics_checked=False,
                    reason=(f'First replication, period {t}: submitted exploration price {p} '
                            f'differs from registered tape {required}. Price domains and adaptive '
                            'actions pass, but the sample paths are not comparable.'))
    if 'status' in submitted or 'synthetic_internal_replications' in submitted:
        return dict(passed=None, feasibility_passed=None, replication_statistics_checked=False,
                    reason='First price trajectory verified. The full replication records need the registered certificate format.')
    if rep!=1 or submitted.get('price_selection')!='largest element of the computed capped-score argmax':
        return reject('Expected the registered first price stream and largest-maximizer rule')
    return dict(passed=True, scope='First price trajectory, seeded offers and largest adaptive maximizer',
                replication_statistics_checked=False, verified_objective_interval=regret)


def check(pid,instance,solution,scratch):
    result = _check_policy(pid,instance,solution,scratch)
    if result.get("passed") is True and "verified_objective_interval" in result:
        lo,hi = map(Fraction,result["verified_objective_interval"])
        # Compare at the precision used by the published scalar. Both endpoints
        # must round to the same binary64 number. Retain the rigorous enclosure.
        if lo <= hi and float(lo) == float(hi):
            result.update(objective=float(lo), objective_verified=True)
    return result


def _check_policy(pid,instance,solution,scratch):
    if not __debug__:
        return dict(passed=None,category='check_error',reason='Verification requires Python assertions')
    raw=instance.read_bytes()
    data=json.loads(raw)
    submitted=json.loads(solution.read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    # Older completed forms use the solution label. Only accept that
    # alias for an unambiguous, fully bound decision envelope.
    if submitted.get('schema_version')=='benchmark.solution.v1':
        if set(submitted)!={'schema_version','problem_id','instance_sha256','decisions'}:
            return dict(passed=False,reason='Unexpected solution envelope fields')
        submitted=dict(submitted,schema_version='benchmark.template.v1')
    if set(submitted)=={'problem_id','instance_sha256','decisions'}:
        submitted=dict(submitted,schema_version='benchmark.template.v1')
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
    if case=='small_03':
        # The scalar noise tape uses trigonometric functions whose final
        # bits can differ between libm implementations. No tolerance applies
        # to decisions, releases, integer counts or the original input hash.
        import importlib.util, math
        spec=importlib.util.spec_from_file_location('archive_scalar_check',target/'check_feasibility.py')
        v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
        equal=v.equal
        def match(value,expected,label):
            if (label in ('seeded node perturbation','fit w') and type(value) is float and math.isfinite(value)
                    and abs(value-expected)<=4*math.ulp(expected)):
                return
            return equal(value,expected,label)
        v.equal=match
        c=v.decode(raw)
        ticks=v.verify_instance(c,digest)
        # Recompute sigmoid enclosures from the input rather than using
        # the rounded mean table inside a submitted certificate.
        means = [v.sigmoid_bounds(Fraction(tick, 16) * Fraction(c['theta_true']))
                 for tick in ticks[:c['T0']]]
        regret = [str(Fraction(sum(row[i] for row in means), 2*v.Q)) for i in (0, 1)]
        actions=submitted.get('actions')
        if isinstance(actions,list) and actions and isinstance(actions[0],dict):
            return _action_records(v,c,submitted,regret)
        if 'status' not in submitted:
            if (submitted.get('actions_replication_id')!=1 or submitted.get('price_selection')!='largest element of the computed capped-score argmax'):
                return dict(passed=False,reason='Wrong action stream')
            stream=v.Tape(c['random_seed'],'explore',1)
            if len(submitted['actions'])!=c['T']:
                return dict(passed=False,reason='Missing price')
            for j,p in enumerate(submitted['actions']):
                expected=stream.uniform_units()/v.P if j<c['T0'] else 1.
                v.equal(v.number(p,'price'),expected,'selected price')
            return dict(passed=True,scope='First price trajectory, seeded offers and largest adaptive maximizer',replication_statistics_checked=False,verified_objective_interval=regret)
        verify_fit=v.verify_fit
        def checked_fit(call,n,cache,w,ridge,history):
            match(call['w'],w,'fit w')
            return verify_fit(call,n,cache,call['w'],ridge,history)
        v.verify_fit=checked_fit
        try:
            v.verify(c,submitted,digest,ticks,[],['submission'])
        except ValueError as exc:
            return dict(passed=False, category='invalid_candidate', reason=str(exc)[:300])
        return dict(passed=True,scope='scalar policy and all simulated decisions',verified_objective_interval=regret)
    
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_03'
        submitted['status']='policy_evaluated'
        submitted['input_sha256']=digest
        if not small: submitted.pop('instance_id',None)
        import math
        from vector_pricing import determinant_interval
        t0=data['T0']
        explore=submitted['exploratory_offers']
        explore.setdefault('seed',data['random_seed'])
        if explore!=dict(stream='independent_uniform_01',length=t0,seed=data['random_seed']):
            return dict(passed=False,reason='Exploration stream mismatch')
        if submitted['actions']!=dict(adaptive_price=1.,adaptive_customers=data['T']-t0,maximizing_interval=[1.,1.]):
            return dict(passed=False,reason='Incorrect adaptive maximizer')
        cache={}
        lower=0.
        interval=(0.,0.)
        used=0
        for j in range(t0,data['T']):
            lo,hi,eig,_=determinant_interval(data,j,cache)
            if used<data['D_infinity']:
                if lo>interval[1]+math.log(2):
                    used+=1
                    interval=(lo,hi)
                    lower=eig
                elif hi>=interval[0]+math.log(2):
                    return dict(passed=None,reason='Strict covariance gate needs an additional certificate')
            # A norm-two parameter yields sigmoid(score)<=sigmoid(2).
            # The covariance bound proves no clipping for any feasible fit.
            if lower<=0 or 1/(1+math.exp(-2))+data['gamma']/math.sqrt(lower)>=1:
                return dict(passed=None,reason='Need the omitted fitted parameters to certify the clipping bound')
        offers=submitted['adaptive_offers']
        return dict(passed=offers==[1.]*(data['T']-t0) and all(type(p) in (int,float) for p in offers),
                    scope='Seeded price stream, covariance gates and all price maximizers',fit_statistics_checked=False, objective=_vector_regret(data))
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get('passed') and data.get('schema') == 'full_rank_private_logistic_trajectory_v1':
        res['objective'] = _vector_regret(data)
    if isinstance(res,bool):
        return {'passed':res}
    return res
