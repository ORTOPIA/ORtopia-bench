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


def _verify(instance, solution, scratch, row, wrapped):
    if wrapped and row.keys() != set(DECISIONS):
        raise ValueError("Missing or unexpected decision fields")
    public = {"instance_sha256", "objective_sense", "status", "objective_value", "variables", "objective_scope"}
    if row.keys() == public and row["status"] == "reference" and not wrapped:
        if row["objective_scope"] != "sample" or row["objective_sense"] != "min":
            raise ValueError("Unexpected policy evaluation scope")
        from solver import solve
        from bus_stats import encode
        with tempfile.TemporaryDirectory() as directory:
            result = solve(instance, Path(directory))
            variables = row["variables"]
            if variables.keys() != {"kind", "action_encoding", "fitted_policy"}:
                raise ValueError("Wrong policy fields")
            match(result["variables"]["kind"], variables["kind"], "kind")
            match(result["variables"]["action_encoding"], variables["action_encoding"], "action encoding")
            policy = _read(Path(directory) / "fitted_policy.json")
            submitted = variables["fitted_policy"]
            if submitted.keys() != {"early", "late", "availability", "forecasts", "method"}:
                raise ValueError("Incomplete fitted policy")
            # Reconstitute training metadata locally, retaining every submitted decision.
            digest = hashlib.sha256(encode(dict(policy, **submitted)) + bytes([10])).hexdigest()
            match(result["variables"]["fitted_policy_sha256"], digest, "fitted policy")
            match(result["objective_value"], row["objective_value"], "objective_value")
            return {"passed": True, "feasible": True, "check_completed": True,
                    "verification_scope": "Registered fitted policy and its held-out sample evaluation",
                    "objective_value": result["objective_value"]}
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
