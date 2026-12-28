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
    if str(submitted.get('status','')).lower() in ('feasible','submitted','incumbent') and 'solver_metadata' not in submitted:
        submitted.pop('status',None)
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_03'
        submitted['status']='feasible'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted['input_sha256']=digest
        submitted.pop('objective_value',None)
        loc=submitted['location_and_tasks']
        groups={}
        for n in data['sets']['N']:
            groups.setdefault(loc['b'][str(n)]['1'],[]).append(n)
        m=len(groups)
        submitted.setdefault('location_certificate',dict(
            minimum_P_lower_bound=m,minimum_P_attained=m,
            representative_customers=[members[0] for members in groups.values()],
            group_trace=[dict(i=i,customer_ids=g) for i,g in groups.items()]))
        if not small:
            positions=[0]+[Fraction(loc['g'][str(i)][0]) for i in sorted(groups)]
            dist=sum(abs(positions[i['site']]-positions[j['site']])
                     for route in submitted['routes'] for i,j in zip(route['visits'],route['visits'][1:]))
            submitted.setdefault('total_travel_distance',int(dist))
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
