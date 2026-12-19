"""Route participant JSON to a whole-model referee. No row matching is a scoring gate."""
from functools import lru_cache
from hashlib import sha256
import os
import re
from pathlib import Path
import shutil
import subprocess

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

    if not status["whole_model_grading"]:
        return dict(receipt, stage="reference-unavailable", reason=status["reason"])
    try:
        doc = judge.unpack(raw)
        if not isinstance(doc, dict):
            return invalid("提交须为 JSON 对象。")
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
                stage="valid-syntax" if validate_only else "structured-math-received",
                format=form, formulas=len(doc["formulas"]), symbols=len(doc["symbols"]),
                reason="已接收带量词和 LaTeX 公式的补交原稿，整模证明单独记录。",
            )
        if form not in status["submission_formats"]:
            return invalid("本题接受 " + "、".join(status["submission_formats"]) + "。字段与类型见 contract_url。")
        if form == "whole-model-1":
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
                                         "instruction": "请用本题字段表中唯一的中文含义填写 bindings 对应项的 meaning。"})
    except (ValueError, UnicodeError, RecursionError) as error:
        return invalid(str(error))

    if validate_only:
        return dict(receipt, stage="valid-syntax", format=form)
    if not lean:
        return dict(receipt, stage="dependency-unavailable", reason="需要指定 Lean 4.8.0 可执行文件。")
    try:
        executable = shutil.which(str(lean)) or str(lean)
        path = Path(executable).resolve()
        version = _toolchain_version(str(path), path.stat().st_mtime_ns)
        if "version 4.8.0," not in version:
            return dict(receipt, stage="dependency-unavailable", reason="需要 Lean 4.8.0，当前为 " + version)
        lean = str(path)
        if form == "formula-meaning-1":
            from . import only_registered
            result = only_registered.evaluate(pid, raw, lean)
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
    """Try the original referee first, then the native intake on a frozen object."""
    import judge
    from . import native_intake
    previous = _dispatch(pid, raw, lean, validate_only=validate_only)
    if previous.get("reason_code") == "missing-business-meaning":
        return previous
    if not validate_only and lean and (pid == "P0029" or previous.get("stage") == "structured-math-received"):
        from . import supplement_certificates
        try:
            doc = judge.unpack(raw)
            if (isinstance(doc, dict) and doc.get("version") in ("formula-meaning-1", "structured-math-1")
                    and isinstance(doc.get("symbols"), list)
                    and isinstance(doc.get("formulas"), list)):
                result = supplement_certificates.verify(pid, doc, judge.problem_folders()[pid], lean)
                if result is not None:
                    return {**previous, **result}
        except (ValueError, TypeError, KeyError, OSError, subprocess.SubprocessError) as exc:
            if previous.get("stage") != "invalid-submission":
                return dict(previous, whole="not-graded", stage="certificate-replay-error", reason=str(exc)[:1600])
    if previous.get("stage") not in ("invalid-submission", "mapping-unresolved"):
        return previous
    try:
        doc = judge.unpack(raw)
        if not isinstance(doc, dict) or doc.get("version") != "formula-meaning-1":
            return previous
        if not validate_only and not lean:
            return dict(previous, stage="dependency-unavailable", reason="需要提供 Lean 4.8.0。")
        if not validate_only and (pid in native_intake.ROLES or pid in native_intake.native_kernel.PROFILES):
            path = Path(shutil.which(str(lean)) or str(lean)).resolve()
            if "version 4.8.0," not in _toolchain_version(
                str(path), path.stat().st_mtime_ns
            ):
                return dict(
                    previous, stage="dependency-unavailable", reason="需要 Lean 4.8.0。"
                )
        return native_intake.inspect(
            pid, raw, judge.problem_folders()[pid], previous, lean, validate_only
        )
    except (ValueError, UnicodeError, RecursionError) as exc:
        return dict(previous, native_intake_error=str(exc))
    except subprocess.TimeoutExpired:
        return dict(
            previous, stage="referee-timeout", reason="原生公式的整模证明达到限时。"
        )
    except (FileNotFoundError, subprocess.CalledProcessError) as exc:
        return dict(previous, stage="dependency-unavailable", reason=str(exc))
