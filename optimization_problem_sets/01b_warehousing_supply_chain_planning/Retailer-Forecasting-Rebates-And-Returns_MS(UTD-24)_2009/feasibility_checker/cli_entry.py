"""Check native decisions for P0471 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0471"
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
    if "objective_value" in row:
        if row.get("objective", row["objective_value"]) != row["objective_value"]:
            raise ValueError("Conflicting objective values")
        row = dict(row, objective=row["objective_value"])
        wrapped = True
    if wrapped:
        solution = scratch / "submitted.json"
        solution.write_text(json.dumps(row, ensure_ascii=False, allow_nan=False), encoding="utf8")
    result = verify(instance, solution)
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
    if "realized_sales" in row or ("certificate" in row and "regimes" not in row):
        return None
    data = _read(instance)
    actions = row["actions"]
    regime = row["selected_regime"]
    if "regimes" in row:
        # Only the selected contracts are decisions. Certificates for
        # alternative menus do not certify optimality in public mode.
        rec = row["regimes"][regime]
        if "forecast" in actions:
            labels = {"N":"N"} if regime=="N" else {"H":"H","L":"L"}
            require_public(actions["forecast"] is (regime=="F") and actions["accept"] == labels,
                           "Inconsistent selected menu")
            if "contracts" in actions and actions["contracts"] != rec["contracts"]:
                raise ValueError("Conflicting selected contracts")
            if "actions" in rec and rec["actions"] != actions:
                raise ValueError("Conflicting acceptance")
            actions = {}
            for label, term in rec["contracts"].items():
                require_public(term.get("intended_signal",label)==label,"Wrong signal")
                actions[label]={k:term[k] for k in ("q","r","t")}
        elif "actions" in rec and rec["actions"]!=actions or "contracts" in rec and rec["contracts"]!=actions:
            raise ValueError("Conflicting selected contracts")
    require_public(regime in ("N","F") and set(actions) == ({"N"} if regime=="N" else {"H","L"}),
                   "Wrong forecasting regime or contract labels")
    require_public(row.get("instance_id", data["instance_id"]) == data["instance_id"], "Instance identity")
    require_public(all(isinstance(v,dict) and set(v)=={"q","r","t"} for v in actions.values()), "Wrong contract fields")
    def q(value):
        require_public(type(value) in (int,float,str), "Invalid contract number")
        return Q(str(value))
    choices = {name:{key:q(x) for key,x in a.items()} for name,a in actions.items()}
    if data.get("grid_sales_layout") == "original-finite-demand-sales-v1":
        from publication_check import ContractViolation, grid_contract_values
        try:
            obj = grid_contract_values(data, choices)
        except ContractViolation as exc:
            return dict(passed=False,feasibility_passed=False,reason=str(exc),
                        verification_scope="Exact rational IC and IR; no tolerance")
    else:
        from publication_verifier import evaluate
        laws = {}
        for state in ("L","H"):
            d = data["demand"][state]
            laws[state] = [(q(x),q(w)) for x,w in zip(d["support"],d["probabilities"],strict=True)]
            require_public(sum(w for x,w in laws[state]) == 1, "Demand mass is not normalized")
        require_public(q(data["reservation_profit"])==0, "Unsupported participation threshold")
        obj, _ = evaluate((*[q(data[k]) for k in ("p","c","k","lambda")], laws), choices)
    for name in ("objective","objective_value","objective_exact"):
        if name in row:
            require_public(abs(q(row[name])-obj) <= Q(1,10**7), "Reported profit differs")
    return dict(passed=True, feasible=True, objective_exact=str(obj),
                verification_scope="Exact expected sales, participation, incentive and profit checks")
