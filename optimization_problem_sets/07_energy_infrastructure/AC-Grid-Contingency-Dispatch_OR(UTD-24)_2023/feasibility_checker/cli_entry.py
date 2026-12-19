"""Check native decisions for P0438 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0438"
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
    from polar_shunt_corridor import replay
    data = _read(instance)
    if data.get("polar_grid_encoding") != "single_circuit_reactive_corridor_v1":
        raise ValueError("Unsupported grid encoding")
    return replay(data, row)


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
    expected = data.get("metadata", {}).get("instance_id")
    if PROBLEM_ID == "P0439" and "base" in row and "contingencies" in row:
        require_public("variables" not in row, "Ambiguous control fields")
        row = dict(row, variables={"base":row["base"],"contingencies":row["contingencies"]})
    if expected is not None and "instance_id" not in row:
        row = dict(row, instance_id=expected)
    return validate_solution(data, row)
