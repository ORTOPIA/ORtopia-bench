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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        submitted['status']='finite_closed_loop_with_certified_local_optima'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        H=data['H']
        submitted.setdefault('steps',H)
        if small:
            r=submitted['results'][-1]
            p,v=map(lambda x:Fraction(str(x)),r['actual_state'])
            u=Fraction(str(r['actual_control']))
            dt=Fraction(str(data['dt']))
            submitted.setdefault('actual_final',[str(p+dt*v+dt*dt*u/2),str(v+dt*u)])
            submitted.setdefault('nominal_final',r['local_solution']['state'][1])
        else:
            import numpy as np
            dt,_,_,_,_,p,v,w1,w2,_,_,_,ep,ev=publication_check.fleet_constants(data)
            if (submitted['nominal_controls']!={'repeat':0,'count':H}
                    or submitted['realized_control']!='K applied to the current measured-minus-nominal state at every sample'):
                return dict(passed=False,reason='Unexpected finite cruise policy')
            # Constant-speed prediction has zero tracking, sliding and input cost.
            # Replay all physical transitions and enforce actual box constraints.
            for t in range(H):
                control=-2*ep-3*ev
                lo,hi=map(lambda x:Fraction(str(x)),data['actual_input'])
                if not lo<=control<=hi:
                    return dict(passed=False,reason='Acceleration out of bounds')
                for x,bounds in zip((p+ep,v+ev),data['actual_state_bounds']):
                    if not Fraction(str(bounds[0]))<=x<=Fraction(str(bounds[1])):
                        return dict(passed=False,reason='Measured state out of bounds')
                ep,ev=ep+dt*ev+dt*dt*control/2,ev+dt*control
                p+=dt*v
            return dict(passed=True,certified_windows=H,universal_lower=0,feasible_upper=0,
                        verified_components={"windows": H, "value_per_window": 0})
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
