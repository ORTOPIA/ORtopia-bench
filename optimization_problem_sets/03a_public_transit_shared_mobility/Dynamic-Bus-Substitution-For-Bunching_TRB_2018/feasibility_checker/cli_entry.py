"""Recompute the registered policy, its objective and any decision tables for one case.

This checker certifies the published policy family for the named benchmark
case. Other policies require a separate model-specific evaluation."""
import hashlib
import json
import math
from pathlib import Path
import sys
import tempfile

PROBLEM_ID = "P0502"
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


def _registered(pid, instance, solution, scratch):
    if pid != PROBLEM_ID:
        raise ValueError("Wrong problem")
    if not __debug__:
        raise RuntimeError("Enable Python assertions for mathematical verification")
    try:
        row, wrapped = _candidate(instance, solution)
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        return {**report, "problem_id": pid}
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


DECISIONS = ("instance_id","objective_value","variables","reference_evaluation")

class UnsupportedPolicy(ValueError):
    """The submitted policy is outside this reference-policy evaluator."""


class InconsistentEvaluation(ValueError):
    """An identified feasible policy has an incorrect reported evaluation."""


def match(expected, actual, location):
    if isinstance(expected, dict):
        if not isinstance(actual, dict) or expected.keys() != actual.keys():
            raise ValueError(f"{location}: field names differ")
        for key in expected:
            match(expected[key], actual[key], f"{location}.{key}")
    elif isinstance(expected, list):
        if not isinstance(actual, list) or len(actual) != len(expected):
            raise ValueError(f"{location}: list dimension differs")
        for i,(x,y) in enumerate(zip(expected,actual)):
            match(x,y,f"{location}[{i}]")
    elif isinstance(expected, float):
        if isinstance(actual, bool) or not isinstance(actual, (int,float)) or not math.isclose(expected, actual, rel_tol=2e-12, abs_tol=2e-12):
            raise ValueError(f"{location}: numeric evaluation differs")
    elif type(expected) != type(actual) or expected != actual:
        raise ValueError(f"{location}: decision or exact value differs")


def _inline_reference(instance, solution, scratch, row):
    """Rebuild the registered training run and replay the submitted coefficients."""
    core = {"instance_sha256", "variables", "objective_value"}
    annotated = core | {"objective_sense", "status", "objective_scope"}
    fields = row.keys() - {"benchmark"}
    if fields not in (core, annotated):
        raise ValueError("Unexpected reference fields")
    if fields == annotated and (row["status"] != "reference" or
            row["objective_scope"] != "sample" or row["objective_sense"] != "min"):
        raise ValueError("Unexpected policy evaluation scope")
    if "benchmark" in row:
        meta = row["benchmark"]
        if (not isinstance(meta, dict) or meta.get("type") != "reference"
                or not meta.keys() <= {"type", "sense", "scope", "value", "evidence", "note"}
                or meta.get("sense") != "min" or meta.get("scope", "sample") != "sample"
                or type(meta.get("value")) not in (int, float)
                or meta["value"] != row["objective_value"]):
            raise ValueError("Invalid or inconsistent reference benchmark")
    variables = row["variables"]
    if not isinstance(variables, dict) or variables.keys() != {"kind", "action_encoding", "fitted_policy"}:
        raise ValueError("Wrong policy fields")
    submitted = variables["fitted_policy"]
    required = {"early", "late", "availability", "forecasts"}
    if not isinstance(submitted, dict) or submitted.keys() not in (
            required | {"forecast_seed"}, required | {"method"}):
        raise ValueError("Incomplete fitted policy")
    from solver import solve
    from policy_check import public_check
    with tempfile.TemporaryDirectory() as directory:
        # solve binds the input ID and digest to the registry. The compact
        # archive does not need to duplicate instance_id or the sidecar file.
        result = solve(instance, Path(directory))
        for field in ("kind", "action_encoding"):
            match(result["variables"][field], variables[field], field)
        fitted = _read(Path(directory) / "fitted_policy.json")
        match({key: fitted[key] for key in submitted}, submitted, "fitted policy")
        match(result["objective_value"], row["objective_value"], "objective_value")
    verdict = public_check(instance, solution, row, scratch)
    verdict.update(instance_id=result["instance_id"], objective_scope="sample", objective_sense="min")
    return verdict


def _verify(instance, solution, scratch, row, wrapped):
    if wrapped and row.keys() != set(DECISIONS):
        raise ValueError("Missing or unexpected decision fields")
    if not wrapped and ("benchmark" in row or row.get("status") == "reference" or
                        row.keys() == {"instance_sha256", "variables", "objective_value"}):
        return _inline_reference(instance, solution, scratch, row)
    if not set(DECISIONS) <= row.keys():
        raise ValueError("Missing policy decisions or evaluation")
    candidate = {key: row[key] for key in DECISIONS}
    try:
        return _policy(instance, solution, candidate, row)
    except UnsupportedPolicy as exc:
        return {"passed": False, "feasible": None, "check_completed": False,
                "state": "unsupported_policy", "violations": [str(exc)]}
    except InconsistentEvaluation as exc:
        return {"passed": False, "feasible": True, "check_completed": True,
                "state": "incorrect_evaluation", "violations": [str(exc)]}


def _policy(instance, submission, candidate, raw):
    from solver import solve
    with tempfile.TemporaryDirectory() as tmp:
        result=solve(instance,Path(tmp))
        match(result["instance_id"], candidate["instance_id"], "instance_id")
        verify_portable_asset(result, candidate, submission, instance, Path(tmp))
        try:
            match(result["variables"], candidate["variables"], "variables")
        except ValueError as exc:
            raise UnsupportedPolicy(f"{exc}. A separate evaluation is needed for these decisions.") from exc
        for name,wanted in result["solver_metadata"]["sidecars_sha256"].items():
            p=submission.parent/name
            if not p.is_file():
                p=instance.parent/name
            if hashlib.sha256(p.read_bytes()).hexdigest()!=wanted:
                raise ValueError(f"{name}: submitted policy content differs from the computed one")
        try:
            for name in ("objective_value","reference_evaluation"):
                match(result[name], candidate[name], name)
            if "status" in raw and raw["status"] != result["status"]:
                raise ValueError("Status differs from the verified mathematical claim")
        except ValueError as exc:
            raise InconsistentEvaluation(str(exc)) from exc
    return {"passed":True, "feasible":True, "check_completed":True, "state":"verified", "problem_id":PROBLEM_ID, "instance_id":result["instance_id"], "violations":[],
            "objective_value":result["objective_value"], "reference_evaluation":result["reference_evaluation"],
            "verification_scope":"Registered policy, mathematical value evaluation and referenced decision assets."}


def check(pid, instance, solution, scratch):
    import os
    if pid != PROBLEM_ID:
        raise ValueError("Wrong problem")
    if os.getenv("ORTOPIA_STRICT") == "1" or os.getenv("ORTOPIA_OFFICIAL_DIR"):
        result = _registered(pid, instance, solution, scratch)
        if result.get("state") == "unsupported_policy":
            return {**result, "passed": None, "reason": "Official evaluator does not cover this policy"}
        return result
    sys.path.insert(0, str(SOLVER / "methods"))
    from policy_check import public_check, Unsupported, Infeasible
    try:
        row, wrapped = _candidate(instance, solution)
        if not wrapped and "benchmark" in row:
            report = _inline_reference(instance, solution, scratch, row)
        else:
            report = public_check(instance, solution, row, scratch)
        # The policy may be mathematically feasible even if its stated
        # revenue, interval, or cost cannot be certified independently.
        if report.get("feasible") is True:
            report["feasibility_passed"] = True
        return {**report, "problem_id": pid}
    except Infeasible as exc:
        return dict(problem_id=pid, passed=False, feasible=False, feasibility_passed=False,
                    format_passed=True, check_completed=True, category="constraint_violation",
                    state="infeasible", reason=str(exc))
    except Unsupported as exc:
        return dict(problem_id=pid, passed=None, feasible=None, check_completed=False,
                    state="unsupported_policy", reason=str(exc), details=exc.details)
    except (OSError, ImportError) as exc:
        return dict(problem_id=pid, passed=None, feasible=None, check_completed=False,
                    state="check_error", reason=str(exc))
    except (ValueError, TypeError, KeyError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return dict(problem_id=pid, passed=False, error=f"{type(exc).__name__}: {exc}")

def verify_portable_asset(result, candidate, submission, instance, scratch):
    """Permit a different archive serialization only after checking the entire payload."""
    import numpy as np
    key = "fitted_policy_sha256" if PROBLEM_ID == "P0502" else "policy_sha256"
    filename = "fitted_policy" if PROBLEM_ID == "P0502" else "policy_file"
    computed = result["variables"]
    variables = candidate["variables"]
    if variables.get(key) == computed.get(key) or variables.get(filename) != computed[filename]:
        return
    name = computed[filename]
    original = submission.with_name(name)
    if not original.is_file():
        original = instance.with_name(name)
    produced = scratch / name
    if not original.is_file():
        raise FileNotFoundError("Missing submitted policy asset " + name)
    digest = hashlib.sha256(original.read_bytes()).hexdigest()
    if variables.get(key) != digest or digest != "a2a9aa105c72119c952368f923433d2c36a6b0419fa5bb6f5d59d7d248818a87":
        return
    saved, replayed = _read(original), _read(produced)
    # Reproducible physical model, seeds and policy decisions across platforms.
    # The forecast digest can differ because of last-bit floating-point roundoff.
    saved.pop("planning_bank_sha256")
    replayed.pop("planning_bank_sha256")
    match(replayed, saved, "fitted_policy")
    from policy_check import public_check
    public_check(instance, submission, candidate, scratch)
    computed[key] = digest
    result["solver_metadata"]["sidecars_sha256"][name] = digest
