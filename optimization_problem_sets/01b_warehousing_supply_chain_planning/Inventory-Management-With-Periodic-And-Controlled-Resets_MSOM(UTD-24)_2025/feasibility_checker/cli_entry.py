"""Check native decisions for P0489 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0489"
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
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        # Only the exact inventory mesh check emits this independently
        # revalued initial policy cost. Do not use the submitted objective.
        if report["passed"]:
            from fractions import Fraction
            for item in report.get("checks", []):
                if isinstance(item, dict) and {"states_checked", "objective", "fresh_value"} <= item.keys():
                    initial = Fraction(item["objective"])
                    report.update(objective=float(initial), objective_exact=str(initial), objective_verified=True)
                    break
        return {**report, "problem_id": pid}
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


def _verify(instance, solution, scratch, row, wrapped):
    sys.path.insert(0, str(SOLVER / "source"))
    from publication_check import check as verify
    public = {"instance_sha256", "objective_sense", "status", "objective_value", "objective_exact",
              "fresh_target_half_lots", "policy_encoding", "actions_by_age"}
    if (not strict_mode() and row.keys() == {"instance_sha256","fresh_target_half_lots","policy_encoding","actions_by_age","objective_value"}):
        from fractions import Fraction
        value = Fraction(row["objective_value"])
        row = dict(row, objective_exact=str(value), objective_value=float(value), objective_sense="min", status="optimal")
    if row.keys() == public and row["status"] == "optimal" and not wrapped:
        row = _restore_policy_certificate(_read(instance), row)
        wrapped = True
    if not strict_mode() and "actions_by_age" in row:
        # A fresh instance need not have a serialization hint. Verify the
        # complete packed certificate using the exact same admissible mesh
        # and Bellman tests as a registered packed input.
        from verify_solution import read_json, verify_inventory_mesh
        data = read_json(instance)
        if "mesh_encoding" not in data:
            encoding = ("zlib-base64 little-endian signed int32, increasing inventory "
                        "at each age; -1 means purge")
            if row.get("policy_encoding") != encoding:
                raise ValueError("Unknown action encoding")
            checks = []
            verify_inventory_mesh(data, row, checks)
            return {"passed": True, "checks": checks}
    if wrapped:
        solution = scratch / "submitted.json"
        solution.write_text(json.dumps(row, ensure_ascii=False, allow_nan=False), encoding="utf8")
    result = verify(instance, solution)
    if isinstance(result, dict) and result.get("passed") is True:
        for check in result.get("checks", ()):
            if isinstance(check, dict) and "initial_lower_and_upper" in check:
                from fractions import Fraction
                lo, hi = map(Fraction, check["initial_lower_and_upper"])
                if lo == hi:
                    result.update(objective_exact=str(lo), objective=float(lo))
                else:
                    result.update(verified_objective_interval=[str(lo), str(hi)])
                break
    return result if isinstance(result, dict) else {"passed": result}


def _restore_policy_certificate(data, row):
    """Recover the omitted renewal value from the submitted actions without optimizing."""
    import base64
    from functools import lru_cache
    import zlib
    from verify_solution import mesh_inventory
    g = mesh_inventory(data)
    np, F, points = g["np"], g["F"], g["endpoints"]
    if float(F(row["objective_exact"])) != row["objective_value"] or len(row["actions_by_age"]) != g["k"]:
        raise ValueError("Inconsistent exact objective or policy length")
    n = len(points)
    position = np.full(g["n"], -1, dtype=np.int64)
    position[points] = np.arange(n)
    tables = []
    for entry in row["actions_by_age"]:
        dec = zlib.decompressobj()
        raw = dec.decompress(base64.b64decode(entry, validate=True), 4*n + 1)
        if not dec.eof or dec.unused_data or len(raw) != 4*n:
            raise ValueError("Invalid action encoding")
        tables.append(np.frombuffer(raw, dtype="<i4"))

    @lru_cache(None)
    def recover(t, inventory):
        # Each continuation cost under a fixed policy is constant + slope * renewal_value.
        if t == g["k"]:
            return inventory * g["half"] * g["cr"], F(1)
        target = row["fresh_target_half_lots"] if t == 0 else int(tables[t][position[inventory]])
        if target == -1 and t:
            return inventory * g["half"] * g["cr"], F(1)
        if type(target) is not int or not inventory <= target < g["n"] or position[target] < 0:
            raise ValueError("Invalid renewal policy action")
        cost, slope = (target-inventory)*g["half"]*g["cu"], F(0)
        for demand, weight in zip(g["atoms"], g["weights"]):
            mass = F(weight, g["wd"])
            hold = min(target, demand)*g["q"][t]
            lost = max(0, demand-target)*g["penalty"]
            intercept, coefficient = recover(t+1, max(0, target-demand))
            cost += mass * (g["half"]*(hold+lost) + g["gamma"]*intercept)
            slope += mass * g["gamma"]*coefficient
        return cost, slope

    cost, slope = recover(0, 0)
    count = (g["k"]+1) * n
    return dict(row, instance_id=data["instance_id"], objective=row["objective_exact"],
                fresh_value=str(cost / (1-slope)), dimensions={"bellman_rows": count, "value_coordinates": count})


def strict_mode():
    import os
    return os.getenv("ORTOPIA_STRICT") == "1" or bool(os.getenv("ORTOPIA_OFFICIAL_DIR"))
