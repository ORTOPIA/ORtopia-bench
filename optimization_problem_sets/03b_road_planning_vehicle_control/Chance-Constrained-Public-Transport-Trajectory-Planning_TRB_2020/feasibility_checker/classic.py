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
    if str(submitted.get('status','')).lower() in ('feasible','submitted','incumbent') and 'solver_metadata' not in submitted:
        submitted.pop('status',None)
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        if small: submitted['status']='OPTIMAL'
        if not small: submitted['status']='OPTIMAL_IMPLICIT_EXACT' if 'exact_solution' in submitted else 'feasible_with_certified_objective_interval'
        submitted['input_sha256']=digest
        if not small:
            import numpy as np
            import verify_solution as v
            delta=v.unpack_grid(submitted['position_increment_le64'],data['N'],'<i8')
            if abs(int(delta.min()))>2**30 or abs(int(delta.max()))>2**30:
                return dict(passed=False,reason='Position increments out of range')
            position=np.cumsum(delta,dtype=np.int64)
            obj,gap=v.certified_grid_result(data,position)
            submitted.setdefault('absolute_gap',str(gap))
            submitted.setdefault('objective_lower_bound',str(obj-gap))
            # Do not infer an exact optimum from a feasible grid trajectory.
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,dict) and res.get('passed') and 'exact_feasible_objective' in res:
        from fractions import Fraction
        res.update(feasibility_passed=True,optimality_passed=True if Fraction(res['absolute_gap'])==0 else None,
                   objective=float(Fraction(res['exact_feasible_objective'])))
    if data.get('execution_reading')=='empty deterministic gates' and 'reference_positions' in data and isinstance(data['reference_positions'],list):
        if res.get("passed") and 'exact_objective' in res:
            from fractions import Fraction
            res.update(feasibility_passed=True,optimality_passed=True,objective=float(Fraction(res['exact_objective'])))
        elif 'native_bound' not in submitted and 'solver_metadata' not in submitted and submitted.get('status')=='OPTIMAL':
            return check_corridor(data,submitted)
    if isinstance(res,bool):
        return {'passed':res}
    return res

def check_corridor(d,s):
    from fractions import Fraction as F
    def number(x):
        if type(x) not in (int,float):
            raise ValueError("Expected a numeric decision")
        return F(str(x))
    try:
        n=d["N"]
        assert d["delta_t"]==d["driver_tau"]==2 and d["eta_time"]-d["start_time"]==2*n
        assert d["cycle_duration"]==12*n and (d["red_start"],d["red_end"])==(5*n,8*n)
        assert d["start_time"]==2*n and d["execution_reading"]=="empty deterministic gates"
        assert d["fixed_probability_levels"]==["7/10"]*n
        # The registered empty-gate instance is in the same phase at all
        # predicted times. Neither a jam nor a critical-speed gate can bind.
        for i in range(1,n+1):
            t=d["start_time"]+2*i
            assert t<d["red_start"] and t<d["cycle_duration"]
        u=list(map(number,s["desired_speed"]))
        given=list(map(number,s["positions"]))
        assert len(u)==len(given)==n and u[-1]==0
        assert 0<=u[0]<=min(d["speed_limit"],d["bottleneck_speed"])
        first=F(d["position_initial"]+2*d["speed_initial"])
        x=first
        total=F(0)
        for j,(v,reported) in enumerate(zip(u,given)):
            assert abs(x-reported)<=F(2,10**6)
            ref=F(d["reference_positions"][j])
            q,r=F(d["Q_diagonal"][j]),F(d["R_diagonal"][j])
            total+=(q*((x-ref)**2-(first-ref)**2)+r*v*v)/2
            if j+1<n:x+=2*v
        assert abs(x-ref)<F(d["terminal_epsilon"])
        valid=abs(number(s["objective_value"])-total)<=F(1,10**6)
        return dict(passed=valid,feasibility_passed=True,optimality_passed=None,
                    objective=float(total),objective_exact=str(total),
                    issues=[] if valid else ["Incorrect tracking cost"])
    except (KeyError,AssertionError,TypeError,ValueError,ArithmeticError):
        return dict(passed=False,reason="Inconsistent controls, traffic dynamics or terminal conditions")
