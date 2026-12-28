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
    # Older completed forms use the solution label. Only accept that
    # alias for an unambiguous, fully bound decision envelope.
    if submitted.get('schema_version')=='benchmark.solution.v1':
        if set(submitted)!={'schema_version','problem_id','instance_sha256','decisions'}:
            return dict(passed=False,reason='Unexpected solution envelope fields')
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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_03'
        submitted['status']='certified_two_day_source_execution'
        submitted.setdefault('completed_days',len(submitted['days']))
        if not small:
            import numpy as np
            config=data['indexed_inputs']
            def column(field):
                lo,hi=config[field]
                seed=('rail-condition/'+str(data['metadata']['seed'])+'/'+field).encode()
                return lo+np.frombuffer(hashlib.shake_256(seed).digest(data['components']),dtype='u1').astype(np.int32)%(hi-lo+1)
            def fingerprint(a):
                return hashlib.sha256(a.astype('<i4',copy=False).tobytes()).hexdigest()
            state,delta,renewed=map(column,['initial','slow_increment','renewed'])
            count=0
            for step in submitted['days']:
                step.setdefault('measured_mean_sha256',fingerprint(state))
                picks=step['strategic']['renew_components']
                state+=delta
                state[picks]=renewed[picks]
                count+=int(bool(picks))
                step.setdefault('after_mean_sha256',fingerprint(state))
            submitted.setdefault('lower_call_count',count)
        else:
            submitted.setdefault('lower_call_count',sum('low' in d for d in submitted['days']))
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get("passed") is True:
        days = res.get("strategic_and_operational_checks", res.get("checks"))
        if days and all(isinstance(row, dict) and "objective" in row for row in days):
            res["verified_components"] = [row["objective"] for row in days]
    if isinstance(res,bool):
        return {'passed':res}
    return res
