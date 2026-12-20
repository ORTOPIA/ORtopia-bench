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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_03'
        submitted['status']='completed_source_incremental_dispatch_policy'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        paths=submitted['trajectories']
        if set(paths)!={f'sign{k}_w{w}' for k in (1,-1) for w in (0,1)}:
            return dict(passed=False,reason='Missing dispatch branch')
        verified={}
        costs={}
        d=publication_check.supply_roots(data)
        for sign in (1,-1):
            for w in (0,1):
                name=f'sign{sign}_w{w}'
                row=publication_check.decode_trace(paths[name])
                if row['sign']!=sign or row['W_min']!=w:
                    return dict(passed=False,reason='Wrong branch in this trace')
                v=publication_check.verify(d,row)
                verified[name]=dict(complete=v['completed'],served=row['served_original'],ordinary=row['scheduled_original'],
                          physical_rides=v['rides_checked'],trains=len(row['train_segments']),
                          relocation_calls=len(row['relocations']),last_arrival=row['maximum_completion_time'],halt=row['halt'])
                costs[name]=[decision.get('objective') for decision in v['verified_relocations']]
        return dict(passed=(costs==submitted['objective'] and submitted.get('sources',verified)==verified),
                    scope='Full dispatch and relocation histories',verified_components=costs)
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
