"""Route participant JSON to a whole-model referee. No row matching is a scoring gate."""
from functools import lru_cache
from hashlib import sha256
import os
import re
from pathlib import Path
import shutil
import subprocess

import proof_limits
from . import basis, general_kernel, general_terms, meanings


@lru_cache(maxsize=8)
def _toolchain_version(executable, modified):
    # The mtime invalidates a cached check when the executable is replaced.
    completed = subprocess.run([executable, "--version"], capture_output=True, text=True,
                               encoding="utf8", timeout=basis.rows.timeout_seconds(), check=True)
    return completed.stdout.strip()


def _dispatch(pid, raw, lean=None, *, validate_only=False):
    import judge

    folder = judge.problem_folders()[pid]
    status = judge.problem_status(pid, folder)
    receipt = {"problem": pid, "mode": "whole-only", "whole": "not-graded",
               "submission_sha256": sha256(raw).hexdigest(), "contract_url": status["contract_url"]}

    def invalid(message):
        return dict(receipt, stage="invalid-submission", reason=message)

    if (folder / "mathematical_model.tex").is_file():
        receipt["reference_sha256"] = sha256((folder / "mathematical_model.tex").read_bytes()).hexdigest()
    if not status["whole_model_grading"]:
        return dict(receipt, stage="reference-unavailable", reason=status["reason"])
    try:
        doc = judge.unpack(raw)
        if not isinstance(doc, dict):
            return invalid("The submission must be a JSON object.")
        form = doc.get("version")
        if form in ("formula-meaning-1", "structured-math-1"):
            try:
                meanings.check_legacy(doc)
            except ValueError as error:
                return dict(invalid(str(error)), reason_code="missing-business-meaning")
        if form == "structured-math-1":
            from . import supplemental_math
            supplemental_math.check(supplemental_math.read_json(raw))
            return dict(
                receipt, mode="supplemental-structured-math",
                stage="valid-syntax" if validate_only else "proof-unavailable",
                whole="not-graded" if validate_only else "unknown",
                format=form, formulas=len(doc["formulas"]), symbols=len(doc["symbols"]),
                reason="This format supports syntax checks only. Use whole-model-1 for a full proof.",
            )
        if form not in status["accepted_input_formats"]:
            return invalid("Accepted formats include " + ", ".join(status["accepted_input_formats"]) + ". See contract_url for fields and types.")
        if pid == "P0468" and form == "queue-policy-1":
            from unified import queue40
            compiled = queue40.compile_policy(doc)
        elif form == "whole-model-1":
            public = general_terms.contract(pid, folder)
            compiled = general_terms.compile_model(doc, public)
        else:
            check = judge.validate_shorthand(pid, raw)
            if check["stage"] != "valid-syntax":
                return invalid(check["reason"])
    except general_terms.Unaligned as error:
        issues = [{"local_id": error.local_key, "code": "unresolved-coordinate"}] if error.local_key else []
        return dict(receipt, stage="mapping-unresolved", reason=str(error),
                    submission_feedback={"action": "revise_mapping_text", "summary": str(error), "issues": issues,
                                         "instruction": "Use the unique English meaning from the field table for each entry in bindings."})
    except (ValueError, UnicodeError, RecursionError) as error:
        return invalid(str(error))

    if validate_only:
        return dict(receipt, stage="valid-syntax", format=form)
    lean = lean or os.getenv("LEAN_BIN") or shutil.which("lean")
    if not lean:
        return dict(receipt, stage="dependency-unavailable", reason="需要指定 Lean 4.8.0 可执行文件。")
    try:
        executable = shutil.which(str(lean)) or str(lean)
        path = Path(executable).resolve()
        version = _toolchain_version(str(path), path.stat().st_mtime_ns)
        if "version 4.8.0," not in version:
            return dict(receipt, stage="dependency-unavailable", reason="需要 Lean 4.8.0，当前为 " + version)
        lean = str(path)
        if pid == "P0468" and form == "queue-policy-1":
            return {**receipt, **queue40.verify(compiled, lean)}
        if form == "formula-meaning-1":
            from . import graph_formula
            result = graph_formula.evaluate(pid, raw, lean)
            return {**receipt, **result}
        result = general_kernel.verify(pid, compiled, lean, cache=os.getenv("RCO_WHOLE_CORE_CACHE"))
    except subprocess.TimeoutExpired:
        return dict(receipt, stage="referee-timeout", reason="编译或验证过程达到配置的时限，未获得完整判定。")
    except (FileNotFoundError, subprocess.CalledProcessError, basis.pilot.grade.MathlibUnavailable) as error:
        return dict(receipt, stage="dependency-unavailable", reason=str(error))
    except ValueError as error:
        reason = str(error)
        if re.search(r"unknown (?:module prefix|package)|object file .* does not exist|"
                     r"cannot find (?:module|file)|no such file or directory", reason, re.I):
            return dict(receipt, stage="dependency-unavailable", reason=reason[:1200])
        raise
    if result.get("whole") == "invalid-submission":
        return invalid(result.get("reason", "提交的数学表达式与本题公开类型不相容。"))
    return {**receipt, **result}


def dispatch(pid, raw, lean=None, *, validate_only=False):
    """Start timing only when a worker actually receives a submission."""
    if validate_only:
        return _dispatch_plan(pid, raw, lean, validate_only=True)
    with proof_limits.proof_window():
        result = _dispatch_plan(pid, raw, lean)
        if proof_limits.expired() or result.get("stage") == "referee-timeout":
            result = {key: result[key] for key in (
                "problem", "submission_sha256", "reference_sha256", "statement_sha256",
                "mode", "criterion", "scope", "contract_url") if key in result}
            result.update(stage="referee-timeout", whole="not-graded", strict_result="not-graded",
                          timeout_phase=proof_limits.current_phase(),
                          reason=f"Lean verification reached the {proof_limits.PROOF_SECONDS} second time limit.")
        result["proof_timeout_seconds"] = proof_limits.PROOF_SECONDS
        return result


def _dispatch_plan(pid, raw, lean, *, validate_only=False):
    """Use the same proof search for every submission, including resubmissions."""
    result = _dispatch(pid, raw, lean, validate_only=validate_only)
    if not validate_only:
        if "business_proof" in result:
            from unified import business_proofs
            business_proofs.bind_submission(result, raw)
        from whole import business_graph
        business_graph.classify(result)
        from unified import verdict32
        verdict32.classify(result)
    result.setdefault("scope", "reference-only")
    result.update(criterion="lean-plan-1",
                  strict_result={"equivalent": "correct", "different": "not-passed",
                                 "unknown": "unknown"}.get(result["whole"], "not-graded"))
    return result
