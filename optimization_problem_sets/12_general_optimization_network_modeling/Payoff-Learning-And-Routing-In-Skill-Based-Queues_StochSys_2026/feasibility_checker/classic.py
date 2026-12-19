"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib
from fractions import Fraction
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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        submitted['status']='optimal_long_run_rate'
        if small:
            import inspect54
            proof=inspect54.independently(data)
            policy=submitted['attaining_admissible_online_policy']
            x=proof['optimal_flow']
            n=data['I']
            loads=[sum(x[j::n]) for j in range(n)]
            queue=[str(sum(Fraction(x[i*n+j],data['mu'][j]-loads[j]) for j in range(n))) for i in range(n)]
            trace=policy['time_40_sample']
            if (policy['constraint_7_limit_by_type']!=queue or policy['true_payoffs_hidden_from_policy'] is not True
                    or sum(trace['completions'])<=0 or trace['completed_learning_level']<2
                    or any(v>k for v,k in zip(trace['payoff'],trace['completions'],strict=True))
                    or any(not 0<=sum(trace['completions'][i*n:(i+1)*n])<=trace['arrivals'][i] for i in range(n))
                    or any(not a-b==q>=0 for a,b,q in zip(trace['first_assignments'],trace['completions'],trace['in_system'],strict=True))):
                return dict(passed=False,reason='Queue or admissibility evidence differs')
            submitted.setdefault('limiting_route_flows',x)
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
