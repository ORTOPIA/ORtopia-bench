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
    if ('actions' in submitted and isinstance(submitted['actions'],dict)
            and 'period_1' in submitted['actions']):
        import compact
        try:
            # Keep exact decimal tokens when checking Bayesian consistency.
            packet=json.loads(solution.read_bytes(),parse_float=Fraction)
            decision=packet.get('decisions',packet)
            return compact.assessment(json.loads(raw,parse_float=Fraction),decision,case)
        except (ValueError,KeyError,ArithmeticError,TypeError,IndexError) as exc:
            return dict(passed=False, category='invalid_assessment',
                        reason='Equilibrium replay: '+str(exc)[:400])
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='case_01'
        submitted['status']='EQUILIBRIUM_CERTIFIED'
        import compact
        submitted.setdefault('solution_concept','perfect_bayesian_equilibrium')
        if small:
            submitted.setdefault('characterization',data['characterization'])
            return compact.evaluate(json.loads(raw,parse_float=Fraction),json.loads(json.dumps(submitted),parse_float=Fraction),case,[])
        submitted.setdefault('model_variant',data['model_variant'])
        return compact.verify(publication_check.read_exact(instance),json.loads(json.dumps(submitted),parse_float=Fraction))
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get("passed") is True:
        for check in res.get("checks", ()):
            if isinstance(check, dict) and "typewise_attained_and_upper" in check:
                values = check["typewise_attained_and_upper"]
                res["verified_components"] = {"ex_ante_per_firm": check["per_firm_ex_ante_interval"][0],
                                              "constrained": values["c"][0], "unconstrained": values["u"][0]}
                break
    if isinstance(res,bool):
        return {'passed':res}
    return res
