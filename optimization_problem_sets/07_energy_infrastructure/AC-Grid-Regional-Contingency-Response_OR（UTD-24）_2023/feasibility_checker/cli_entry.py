"""Check native decisions for P0439 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0439"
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


def _verify(instance, solution, scratch, row, wrapped):
    from ac_ring439 import check439
    data = _read(instance)
    if data.get("ac_grid_storage") != "primitive_outage_ring_v1":
        raise ValueError("Unsupported grid encoding")
    return check439(data, row)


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
    from native_check import validate_solution
    data = _read(instance)
    if "polar_grid_encoding" in data or "ac_grid_storage" in data:
        return None
    if "metadata" not in data:
        # The generator leaves off the provenance label. Use the exact file
        # digest as the name for this replay, preserving all physical fields.
        data = dict(data, metadata={"instance_id": hashlib.sha256(instance.read_bytes()).hexdigest()})
    expected = data.get("metadata", {}).get("instance_id")
    if PROBLEM_ID == "P0439" and "base" in row and "contingencies" in row:
        require_public("variables" not in row, "Ambiguous control fields")
        return verify_published_grid(data,row)
    if expected is not None and "instance_id" not in row:
        row = dict(row, instance_id=expected)
    return validate_solution(data, row)


def verify_published_grid(data, row):
    from original_check import check
    from native_check import finite_number
    raw = data["raw"]
    require_public(set(row["contingencies"]) == set(raw["contingencies"]), "Incomplete contingency set")
    witness = {"base":None, "contingencies":{}, "cost":{}, "objective":finite_number(row["objective_value"])}
    def slack(s):
        require_public(len(s["segments"])==3, "Wrong penalty dimensions")
        return {"aggregate":finite_number(s["total"]), "segments":[finite_number(x) for x in s["segments"]]}
    for case,s in [(None,row["base"]), *row["contingencies"].items()]:
        event = raw["contingencies"].get(case)
        for f in ("buses","generators","lines","transformers"):
            require_public(set(s[f]) == set(raw[f]), "Wrong network elements")
        stage = dict(v={},theta={},b={},p={},q={},flow={"line":{},"transformer":{}},
                     branch_slacks={"line":{},"transformer":{}}, bus_slacks={},
                     Delta=finite_number(s["Delta"]) if case is not None else 0.,
                     c_sigma=finite_number(s["penalty_cost"]))
        for name,b in s["buses"].items():
            for key, col in (("v","v"),("theta","theta"),("b","b_CS")):
                stage[key][name] = finite_number(b[col])
            stage["bus_slacks"][name] = {typ:slack(b["slack"][typ]) for typ in ("P+","P-","Q+","Q-")}
        for name,g in s["generators"].items():
            active = bool(raw["generators"][name]["STAT"]) and not (event and event["type"]=="generator" and event["equipment"]==name)
            require_public(g["in_service"] is active, "Wrong generator service status")
            for key in ("p","q"):
                stage[key][name] = finite_number(g[key])
            if case is None and active:
                weights = g["cost_weights"]
                witness["cost"][name] = {"c":finite_number(g["cost"]), "weights":[finite_number(weights[str(i+1)]) for i in range(len(weights))]}
        for kind, flag in (("line","ST"),("transformer","STAT")):
            for name,b in s[kind+"s"].items():
                if not raw[kind+"s"][name][flag]:
                    continue
                active = not (event and event["type"]==kind and event["equipment"]==name)
                require_public(b["in_service"] is active, "Wrong branch service status")
                stage["branch_slacks"][kind][name] = slack(b["slack"])
                if active:
                    stage["flow"][kind][name] = {f.replace("_",""):finite_number(b[f]) for f in ("p_o","q_o","p_d","q_d")}
        if case is None:
            witness["base"] = stage
        else:
            witness["contingencies"][case] = stage
    result = check(data, witness, tolerance=1e-6, enforce_generation_provenance=False)
    difference = abs(result["original_objective"]-witness["objective"])
    result["passed"] = bool(result["passed"] and difference<=1e-7)
    result["objective_difference"] = difference
    return result
