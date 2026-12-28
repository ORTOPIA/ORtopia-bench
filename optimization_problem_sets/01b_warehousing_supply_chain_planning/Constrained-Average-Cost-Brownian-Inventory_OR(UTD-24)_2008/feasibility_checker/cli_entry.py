"""Check native decisions for P0523 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys
from fractions import Fraction as F
from decimal import Decimal

PROBLEM_ID = "P0523"
SOLVER = Path(__file__).resolve().parents[1] / "solver_code"


def _read(path):
    def unique(pairs):
        values = dict(pairs)
        if len(values) != len(pairs):
            raise ValueError("Duplicate JSON property")
        return values

    def invalid(value):
        raise ValueError("Invalid JSON number " + value)

    def finite(value):
        x = float(value)
        if not math.isfinite(x):
            raise ValueError("Nonfinite number")
        return x

    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique,
                      parse_constant=invalid, parse_float=Decimal)


def _candidate(instance, solution):
    raw = _read(solution)
    if type(raw) is not dict:
        raise ValueError("Expected a submission object")
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if raw.get("instance_sha256", digest) != digest or raw.get("problem_id", PROBLEM_ID) != PROBLEM_ID:
        raise ValueError("Wrong problem or instance identity")
    if not any(key in raw for key in ("schema_version", "contract_sha256", "representation", "template")):
        return raw, False
    fields = {"schema_version", "problem_id", "instance_sha256", "decisions"}
    if raw.get("schema_version") == "benchmark.template.v1":
        if not fields <= raw.keys() <= fields | {"instructions"}:
            raise ValueError("Fill the template and remove its blank marker")
    else:
        raise ValueError("Supply native decisions or a completed benchmark.template.v1")
    if type(raw["decisions"]) is not dict or not raw["decisions"]:
        raise ValueError("Missing decision object")
    return raw["decisions"], True


def check(pid, instance, solution, scratch):
    if pid != PROBLEM_ID:
        raise ValueError("Wrong problem")
    if not __debug__:
        raise RuntimeError("Enable Python assertions for mathematical verification")
    try:
        row, wrapped = _candidate(instance, solution)
        if not strict_mode():
            result = public(instance, solution, row, scratch)
            if result is not None:
                return {**result, "problem_id": pid}
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        return {**report, "problem_id": pid}
    except Unsupported as exc:
        return dict(passed=None, problem_id=pid, state="unsupported_policy", check_completed=False, reason=str(exc))
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


def _verify(ipath, spath, scratch, row, wrapped):
    from grid_check import original, verify_grid
    METHODS = SOLVER / "methods"
    data = _read(ipath)
    signed = hashlib.sha256(ipath.read_bytes()).hexdigest()
    if wrapped:
        if row.keys() != {"instance_id", "objective_value", "variables", "reference_evaluation"}:
            raise ValueError("Missing or unexpected decisions")
        payload = {"instance_sha256": signed}
    else:
        payload = row
    signed=payload.get('instance_sha256',payload.get('solver_metadata',{}).get('instance_sha256'))
    if signed!=hashlib.sha256(ipath.read_bytes()).hexdigest():
        raise ValueError('Input fingerprint mismatch')
    if 'original_optimum_certificate' in payload and 'reference_policy' in payload:
        verified=original.audit_case(payload,ipath)
        return dict(passed=True,target='continuous',**verified)
    if 'selected_index' in payload and 'original_feasible_policy' in payload:
        if payload['instance_id']!=data['metadata']['instance_id']:
            raise ValueError('Incorrect instance identifier')
        return dict(passed=True,target='grid',**verify_grid(ipath,payload))
    if 'verified_feasible_coordinates' in payload and 'native_coordinates' in payload:
        levels=tuple(F(payload['verified_feasible_coordinates'][key]) for key in ('q','Q','S'))
        q,Q,S=levels
        if payload['instance_id']!=data['metadata']['instance_id'] or not (0<q<=Q<S<=F(data['M']) and q<=F(data['u']) and S-Q<=F(data['d'])):
            raise ValueError('Invalid continuous native policy')
        original.mp.dps=original.iv.dps=85
        value,exact=original.cost_from_ode(data,levels)
        lo,hi=map(F,payload['verified_original_cost_interval'])
        if not (lo<=exact<=hi if exact is not None else original.interval(lo)<=value<=original.interval(hi)):
            raise ValueError('Native policy cost disagrees with the original boundary equations')
        if hi-lo>F(1,10**12):
            raise ValueError('Native policy cost interval is too wide')
        return dict(passed=True,target='continuous',verification_scope='feasibility and cost of the corrected native policy')
    if payload.get('template') or row['instance_id']!=data['metadata']['instance_id']:
        raise ValueError('Instance identifier or submission state is invalid')
    e=row['reference_evaluation']
    scope=e['value_scope']
    vals=e['value']
    variables=row['variables']
    policy={name:str(variables[name]) for name in ('q','Q','S')}
    q,Q,S=(F(policy[name]) for name in ('q','Q','S'))
    if not (0<q<=Q<S<=F(data['M']) and q<=F(data['u']) and S-Q<=F(data['d'])):
        raise ValueError('Proposed band violates an original capacity or adjustment limit')
    lo,hi=map(F,vals['interval'])
    original.mp.dps=original.iv.dps=85
    enclosed,exact=original.cost_from_ode(data,(q,Q,S))
    if not (lo<=exact<=hi if exact is not None else original.interval(lo)<=enclosed<=original.interval(hi)):
        raise ValueError('Proposed cost fails the original boundary-value equations')
    if hi-lo>F(1,10**12):
        raise ValueError('The submitted policy-cost interval must have width at most 1e-12')
    scalar=row.get('objective_value')
    if scalar is not None and abs(F(scalar)-(lo+hi)/2)>F(1,10**12):
        raise ValueError('Scalar objective disagrees with the verified policy cost')
    if scope=='grid':
        if e['value_type']!='grid_optimal_cost_interval' or row.get('status','OPTIMAL_POLICY')!='OPTIMAL_POLICY':
            raise ValueError('Inconsistent grid status or objective tag')
        result=verify_grid(ipath,dict(instance_sha256=signed,selected_index=variables['grid_index'],
                           original_feasible_policy=policy,original_policy_cost_interval=vals['interval']))
        return dict(passed=True,target=scope,**result)
    if scope!='continuous' or e['value_type']!='continuous_policy_cost_interval':
        raise ValueError('Unknown model scope or objective type')
    flag=row.get('status','EPSILON_OPTIMAL')
    if flag not in ('EPSILON_OPTIMAL','OPTIMAL'):
        raise ValueError('Unknown continuous optimality claim')
    lower,upper=vals['continuous_optimum_interval']
    cert=row.get('certificate')
    if cert is None:
        # A compact submission may omit a root box. Build a new one from
        # the original inputs, then verify the submitted policy against it.
        sys.path.insert(0,str(METHODS/'continuous'))
        from band_math.solve import solve
        cert=solve(data)['original_optimum_certificate']
    candidate=dict(instance_id=row['instance_id'],instance_sha256=signed,variables=policy,
                   reference_policy=policy,reference_cost_interval=vals['interval'],
                   original_lower_bound=lower,original_upper_bound=upper,optimal_policy_gap_upper=vals['absolute_gap_upper'],
                   original_optimum_certificate=cert,global_optimum_proved=flag=='OPTIMAL',status=flag,
                   objective_value=float((lo+hi)/2))
    checked=original.audit_case(candidate,ipath)
    return dict(passed=True,target=scope,**checked)


class Unsupported(Exception):
    pass


def strict_mode():
    import os
    return os.getenv("ORTOPIA_STRICT") == "1" or bool(os.getenv("ORTOPIA_OFFICIAL_DIR"))


def require_public(ok, message):
    if not ok:
        raise ValueError(message)


def support(ok, message):
    if not ok:
        raise Unsupported(message)


def public(instance, solution, row, scratch):
    e = row.get("reference_evaluation")
    if "variables" not in row or ("reference_evaluation" in row and not (
            isinstance(e,dict) and set(e)=={"model_scope","original_policy_cost_interval"}
            and e["model_scope"]=="finite_grid"
            and set(row) <= {"instance_id","variables","reference_evaluation","objective_value"})):
        return None
    from grid_check import original
    d, v = _read(instance), row["variables"]
    require_public(row.get("instance_id", d["metadata"]["instance_id"])==d["metadata"]["instance_id"], "Wrong instance")
    require_public(set(v) in ({"q","Q","S"},{"q","Q","S","grid_index"}), "Incorrect policy fields")
    require_public(all(type(v[n]) in (int,str,Decimal) for n in ("q","Q","S")), "Invalid band coordinates")
    q,Q,S = (F(v[n]) for n in ("q","Q","S"))
    M,u,delta = (F(d[n]) for n in ("M","u","d"))
    require_public(0<q<=Q<S<=M and q<=u and S-Q<=delta, "Infeasible continuous band")
    if "grid_index" in v:
        n = d["grid"]["levels"]
        i,j,k = (v["grid_index"][name] for name in ("i","j","k"))
        require_public(all(type(x) is int for x in (i,j,k)) and 1<=i<=n and 1<=j<=n and 0<=k<n and
                       q==u*i/n and S-Q==delta*j/n and Q==q+(M-q-delta*j/n)*k/(n-1), "Grid coordinates disagree")
    original.mp.dps = original.iv.dps = 85
    interval, exact = original.cost_from_ode(d,(q,Q,S))
    value = float(exact if exact is not None else interval.mid)
    if row.get("objective_value") is not None:
        require_public(type(row["objective_value"]) in (int,Decimal) and
                       math.isclose(value,float(row["objective_value"]),rel_tol=1e-11,abs_tol=1e-11),"Incorrect band cost")
    if e is not None:
        n = d["grid"]["levels"]
        step = M-q-(S-Q)
        i, j = q*n/u, (S-Q)*n/delta
        k = (Q-q)*(n-1)/step if step else F(0)
        require_public(all(x.denominator==1 for x in (i,j,k)) and 1<=i<=n and 1<=j<=n
                       and 0<=k<n and Q==q+step*k/(n-1), "Band is outside the declared finite grid")
        bounds = e["original_policy_cost_interval"]
        require_public(type(bounds) is dict and set(bounds)=={"lower","upper"} and
                       all(type(x) in (int,Decimal) for x in bounds.values()), "Invalid cost interval")
        # Certify enclosure, not just agreement with the rounded midpoint.
        lower, upper = bounds["lower"], bounds["upper"]
        if exact is not None:
            enclosed = F(lower) <= F(exact) <= F(upper)
        else:
            enclosed = original.iv.mpf(str(lower)).b <= interval.a and interval.b <= original.iv.mpf(str(upper)).a
        if not enclosed:
            return dict(passed=False,feasible=True,objective_verified=False,objective_value=value,
                        reason="Claimed interval does not enclose the independent policy cost")
    return dict(passed=True,feasible=True,objective_value=value,
                verification_scope="Band feasibility and independent boundary-value cost, without an optimality claim")
