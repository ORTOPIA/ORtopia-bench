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
        submitted['status']='certified_original_positive_payment_optima'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        if 'certificate' not in submitted:
            import power_night
            # Charge recourse is conditional on the candidate's trip chains.
            # Never use the witness schedule stored by an instance generator.
            chains=submitted['energy_chains']
            verified={name:publication_check.economic_and_grid(data,submitted,name)
                      for name in ('shared_charging','individual_charging_relaxation')}
            contributions={Fraction(row['global_value_original_positive_payment'])-Fraction(submitted[name]['cost'])
                           for name,row in verified.items()}
            if len(contributions)!=1:
                return dict(passed=False,reason='Inconsistent external load and demand response cost')
            fixed=contributions.pop()
            base={'expected_external_load_pv_and_dr_cost':str(fixed)}
            bound=dict(data,transit_witness={'chains':[{'chain':chain} for chain in chains]})
            modes=('individual','shared','unmasked_individual')
            result={}
            for mode in modes:
                part=power_night.unmasked(bound) if mode=='unmasked_individual' else power_night.network(bound,mode)
                part=json.loads(json.dumps(part))
                part['market_and_follower_payment']=str(fixed+Fraction(part['energy_cost']))
                report=publication_check.check_night(data,dict(actual_chains=chains),mode,part,base)
                result[mode]=report['attained_economic_value']
            return dict(passed=result==submitted['objective'],scope='Daytime primal and dual, cyclic recourse rebuilt for the submitted chains and independently verified',
                        cyclic_schedule_reconstructed=True,verified_components=result)
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
