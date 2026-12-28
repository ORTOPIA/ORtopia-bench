"""Check native decisions for P0474 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0474"
TARIFF_SCOPE = "minimize_maximum_absolute_commission_implementation_error"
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
                      parse_constant=invalid, parse_float=finite)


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
    if raw.get("schema_version") in ("benchmark.template.v1", "benchmark.solution.v1"):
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
        # A compact finite tariff certifies the uniform implementation
        # error, not a whole-line expected profit or a continuous bound.
        if ("actions" in row and "continuous_certificate" not in row
                and "report_tariff_bands" in _read(instance)):
            result = _check_tariff(instance, row)
            return {**result, "problem_id": pid}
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


def _verify(instance, solution, scratch, row, wrapped):
    sys.path.insert(0, str(SOLVER / "source"))
    from publication_check import check as verify
    if wrapped:
        solution = scratch / "submitted.json"
        solution.write_text(json.dumps(row, ensure_ascii=False, allow_nan=False), encoding="utf8")
    result = verify(instance, solution)
    # Only the continuous envelope contract uses the whole-line expected profit.
    if (isinstance(result, dict) and result.get("passed") is True
            and result.get("source_fixed_whole_real_line") is True
            and result.get("all_20_input_fields_checked") is True
            and "finite_menu_bands" not in result and "finite_objective" not in result):
        result["objective"] = float(result["independent_objective_reference"])
    return result if isinstance(result, dict) else {"passed": result}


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
    from fractions import Fraction as Q
    if ('commission_schedule' in row and 'actions' not in row and 'continuous_certificate' not in row
            and row.get('schema')=='P0474.solution.v1'):
        d=_read(instance)
        require_public(row['instance_id']==d['metadata']['instance_id'] and
                       row['input_sha256']==hashlib.sha256(instance.read_bytes()).hexdigest(),'Menu identity')
        sched=row['commission_schedule']
        inverse=(isinstance(sched,dict) and (
            (sched.get('formula')=='alpha(psi)=max(0,a-(A/k)*Phi(-z)/phi(z))'
             and sched.get('domain')=='all_real_signals' and sched.get('z')=='(psi-theta)/s'
             and sched.get('type')=='positive_part_inverse_hazard')
            or (sched.get('formula')=='max(0,wholesale_margin-A*Phi(-z)/(k*phi(z)))'
                and sched.get('domain')=='R' and sched.get('z')=='(psi-theta)/signal_standard_deviation'
                and sched.get('evaluator')=='positive_part_inverse_hazard')))
        if inverse and ('profit_report_bands' in d or 'report_tariff_bands' in d):
            margin=Q(str(sched.get('a',sched.get('wholesale_margin'))))
            coeff=Q(str(sched['A']))/Q(str(sched['k']))
            sigma=Q(str(sched.get('s',sched.get('signal_standard_deviation'))))
            require_public(min(margin,coeff,sigma)>0 and sched['theta']==d['theta']
                           and margin==Q(str(d['wholesale_price']))-Q(str(d['c']))
                           and sigma==Q(str(d['derived']['signal_standard_deviation']))
                           and sched['A']==d['derived']['A'] and sched['k']==d['k'],
                           'Unsupported commission parameters')
            # The Mills ratio M(z)=Phi(-z)/phi(z) is strictly decreasing:
            # M'=z*M-1<0 (for z>0, integrate t/z>1 over the upper tail).
            # On z>coeff/margin the submitted positive part is active.
            # It cannot be constant on the final unbounded signal band, or
            # on any positive-width bin of the normalized commission itself.
            if 'profit_report_bands' in d:
                layout=d['profit_report_bands']
                require_public(layout['coordinate']=='standardized_private_signal' and layout['bands']>1,
                               'Unsupported signal partition')
                z=max(layout['right'],int(coeff/margin))+1
                witness=f'z={z} and z={z+1} are in the same final band but have different rates'
            else:
                n=d['report_tariff_bands']
                require_public(type(n) is int and n>0 and margin==Q(str(d['wholesale_price']))-Q(str(d['c']))
                               and sched['A']==d['derived']['A'] and sched['k']==d['k'],
                               'Different normalized commission coordinates')
                witness=f'Normalized rates {Q(1,4*n)} and {Q(3,4*n)} are distinct in the first tariff band'
            return dict(passed=False,feasibility_passed=False,reason=witness,
                        verification_scope='Registered piecewise-constant tariff family only; continuous relaxation not judged')
    return None


def _check_tariff(instance, row):
    from fractions import Fraction as Q
    d = _read(instance)
    a = row["actions"]
    require_public(isinstance(a, dict), "Expected one menu object")
    require_public(not (row.keys() & {"global_regret_bound", "objective_enclosure", "commission_schedule",
                                     "continuous_certificate", "model_scope", "schema"}),
                   "A finite tariff cannot certify a continuous objective")
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    require_public(row.get("problem_id", PROBLEM_ID) == PROBLEM_ID and
                   row.get("instance_sha256", digest) == row.get("input_sha256", digest) == digest,
                   "Wrong tariff identity")
    require_public(all(row.get(key, "min") == "min" for key in ("objective_sense", "sense", "direction")),
                   "Wrong tariff objective sense")
    n, den = d["report_tariff_bands"], a["denominator"]
    require_public(row.get("objective_scope") == TARIFF_SCOPE,
                   "This compact menu needs an explicit finite-band objective scope")
    require_public(type(n) is int and 0<n<=5000000 and type(den) is int and den>0 and type(a["bands"]) is int and a["bands"]==n,
                   "Invalid menu dimension or denominator")
    require_public(a["inactive_commission"]==a["rent_constant"]==0 and
                   (a["type_coordinate"],a["rent_rule"],a["salary_rule"]) ==
                   ("positive_part_raw_marginal_commission_over_margin","integral_of_posted_commission","source_envelope"),
                   "Invalid participation or salary rules")
    common = {"format", "bands", "denominator", "inactive_commission", "rent_constant",
              "type_coordinate", "rent_rule", "salary_rule"}
    if a["format"]=="affine_scaled_numerators":
        require_public(a.keys() == common | {"first", "step"}, "Conflicting menu encodings")
        start,step = a["first"],a["step"]
        require_public(type(start) is int and type(step) is int and step>=0, "Malformed tariff sequence")
        levels = (start+j*step for j in range(n))
    else:
        require_public(a["format"]=="scaled_numerators" and a.keys() == common | {"values"} and
                       isinstance(a["values"], list) and len(a["values"])==n, "Wrong menu size")
        levels = a["values"]
    previous = error = 0
    for j,x in enumerate(levels):
        require_public(type(x) is int and previous<=x<=den, "Nonmonotone or out-of-domain rate")
        error = max(error, abs(n*x-j*den), abs(n*x-(j+1)*den))
        previous = x
    obj = (Q(str(d["wholesale_price"]))-Q(str(d["c"])))*Q(error,n*den)
    # Every constant approximating the two endpoints incurs at least half a band.
    # A menu of midpoints attains that error. This argument is for the finite tariff only.
    margin = Q(str(d["wholesale_price"])) - Q(str(d["c"]))
    require_public(margin > 0, "Expected a positive margin")
    optimal = 2 * error == den
    if "objective_value" in row:
        require_public(type(row["objective_value"]) in (int,float) and math.isclose(row["objective_value"],float(obj),abs_tol=1e-12,rel_tol=1e-12),
                       "Incorrect maximum commission error")
    if "objective_exact" in row:
        require_public(type(row["objective_exact"]) in (int, str) and Q(row["objective_exact"]) == obj,
                       "Incorrect exact commission error")
    if "benchmark" in row:
        annotation = row["benchmark"]
        require_public(isinstance(annotation, dict) and annotation.get("type") == "optimal"
                       and annotation.get("scope") == TARIFF_SCOPE and annotation.get("sense") == "min"
                       and Q(annotation["value"]) == margin / (2*n), "Conflicting tariff benchmark")
    return dict(passed=True,feasible=True,objective_exact=str(obj),continuous_optimality_checked=False,
                objective_scope=TARIFF_SCOPE,objective_sense="min",finite_menu_bands=n,all_rates_checked=True,
                optimality_passed=optimal, claim_verified=optimal if row.get("status") == "optimal" else None,
                optimality_scope="finite_instance", verified_optimum=float(margin / (2*n)),
                verification_scope="Finite tariff monotonicity, participation and exact error at both endpoints of every band")
