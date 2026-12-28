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
        # Compact solutions contain just the chosen contract(s). Verify
        # their incentive constraints and rederive the competing profit caps.
        if ((strict_mode() or "benchmark" in row) and "selected_regime" in row and "actions" in row
                and "regimes" not in row and "certificate" not in row):
            return compact(instance, solution, wrapped)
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

def _grid_bounds(data):
    """Exact upper bounds for two disjoint uniform integer demand ranges."""
    from fractions import Fraction as Q
    from publication_check import sales_grid

    p, c, k, a = (Q(data[name]) for name in ("p", "c", "k", "lambda"))
    b = 1 - a
    hi, lo = (data["demand"][s] for s in ("H", "L"))
    for law in (lo, hi):
        support(law["kind"] == "equiprobable_consecutive_integers" and
                type(law["first"]) is int and type(law["count"]) is int
                and law["first"] >= 0 and law["count"] > 0, "Unsupported grid law")
    top = hi["first"] + hi["count"] - 1
    low_top = lo["first"] + lo["count"] - 1
    support(0 < a < 1 and p > c > 0 and k >= 0 and low_top <= hi["first"]
            and data["reservation_profit"] == 0, "Unsupported contract model")

    def maximum(f, end):
        # Concave piecewise linear with integer knots.
        left, right = 0, end
        while left < right:
            mid = (left + right) // 2
            if f(mid) < f(mid + 1):
                left = mid + 1
            else:
                right = mid
        return f(left)

    def limits(q):
        high, low = sales_grid(data, q, "H"), sales_grid(data, q, "L")
        return p * (a * high + b * low) - c * q, p * low - c * q + k / b

    # Same IC/IR ceilings as publication_verifier.global_bounds. Their
    # minimum is concave; the only possible additional knot is a crossing.
    # The difference of the ceilings is nondecreasing by demand dominance.
    no_forecast = maximum(lambda q: min(limits(q)), top)
    left, right = 0, top
    while left + 1 < right:
        mid = (left + right) // 2
        x, y = limits(mid)
        if x < y:
            left = mid
        else:
            right = mid
    x, y = limits(left)
    u, v = limits(right)
    if x < y and u > v:
        crossing = x + (u - x) * (y - x) / (u - v + y - x)
        no_forecast = max(no_forecast, crossing)

    # F separates after bounding the information rent. For q <= low_top,
    # high sales equal q. Beyond low_top the adjusted low term decreases.
    high_cap = maximum(lambda q: p * sales_grid(data, q, "H") - c * q, top)
    low_cap = maximum(lambda q: p * sales_grid(data, q, "L") - (a * p + b * c) * q, low_top)
    return {"N": no_forecast, "F": a * high_cap + low_cap - k}


def compact(instance, solution, wrapped):
    from decimal import Decimal
    from fractions import Fraction as Q
    from publication_verifier import decode, evaluate, global_bounds, inspect_instance

    def number(x):
        require_public(type(x) in (int, Decimal, str), "Invalid rational contract number")
        return Q(x)

    raw = instance.read_bytes()
    data = decode(raw)
    doc = decode(solution.read_bytes())
    row = doc["decisions"] if wrapped else doc
    allowed = {"instance_id", "problem_id", "instance_sha256", "objective_sense", "status",
               "selected_regime", "actions", "objective", "objective_value", "objective_exact",
               "realized_sales", "benchmark"}
    require_public(row.keys() <= allowed, "Unexpected compact solution fields")
    digest = hashlib.sha256(raw).hexdigest()
    require_public(row.get("instance_id", data["instance_id"]) == data["instance_id"]
                   and row.get("problem_id", PROBLEM_ID) == PROBLEM_ID
                   and row.get("instance_sha256", digest) == digest,
                   "Wrong contract instance")
    regime = row["selected_regime"]
    actions = row["actions"]
    require_public(regime in ("N", "F") and isinstance(actions, dict)
                   and set(actions) == ({"N"} if regime == "N" else {"H", "L"}),
                   "Wrong forecasting regime or contract labels")
    require_public(all(isinstance(v, dict) and set(v) == {"q", "r", "t"} for v in actions.values()),
                   "Expected a quantity, rebate and transfer per contract")
    choices = {s: {k: number(x) for k, x in term.items()} for s, term in actions.items()}

    if data.get("grid_sales_layout") == "original-finite-demand-sales-v1":
        from publication_check import ContractViolation, grid_contract_values, grid_sales_check
        bounds = _grid_bounds(data)
        try:
            profit = grid_contract_values(data, choices)
        except ContractViolation as exc:
            return dict(passed=False, problem_id=PROBLEM_ID, feasibility_passed=False,
                        category="constraint_violation", reason=str(exc))
        # Missing auxiliary sales are uniquely determined by min(q, demand).
        # If supplied, check every value against that identity.
        if "realized_sales" in row:
            witness = dict(actions=choices, realized_sales=row["realized_sales"])
            require_public(grid_sales_check(data, witness), "Invalid realized sales")
    else:
        require_public("realized_sales" not in row, "Unexpected grid sales on explicit demand")
        model, knots, _ = inspect_instance(data, len(raw), [])
        # evaluate() verifies each contract's domain, participation and
        # incentive inequalities before the two profit bounds are compared.
        try:
            profit, _ = evaluate(model, choices)
        except ValueError as exc:
            if " violated by " not in str(exc) and "outside nonnegative domain" not in str(exc):
                raise
            return dict(passed=False, problem_id=PROBLEM_ID, feasibility_passed=False,
                        category="constraint_violation", reason=str(exc))
        bounds, _ = global_bounds(model, knots, [])
    upper = max(bounds.values())
    require_public(profit <= bounds[regime], "Profit exceeds the regime bound")
    require_public(row.get("objective_sense", "max") == "max", "Incorrect profit sense")
    for key in ("objective_exact", "objective", "objective_value"):
        if key in row:
            value = row[key]
            rounded = key != "objective_exact" and isinstance(value, Decimal) and value == Decimal(str(float(profit)))
            require_public(rounded or number(value) == profit, "Reported profit differs from contract profit")
    if "benchmark" in row:
        claim = row["benchmark"]
        require_public(claim["type"] == "optimal" and claim["sense"] == "max"
                       and number(claim["value"]) == profit, "Inconsistent profit benchmark")
    if "benchmark" in row or str(row.get("status", "")).lower() in ("optimal", "exact_optimal"):
        require_public(profit == upper, "Selected profit does not attain the global bound")
    return dict(passed=True, problem_id=PROBLEM_ID, feasible=True, feasibility_passed=True,
                objective_verified=True, objective_exact=str(profit), objective_sense="max",
                optimality_checked=True, optimality_passed=True if profit == upper else None,
                regime_upper_bounds={k: str(v) for k, v in bounds.items()},
                verification_scope="Exact IC/IR, expected sales and both regime profit bounds")
