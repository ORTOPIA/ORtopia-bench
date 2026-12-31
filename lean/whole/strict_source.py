"""Strict source comparison for typed open models and reviewed manuscript projections.

Only compiler-generated terms and reviewed modules enter Lean. No result is
read from a receipt or selected by a problem ID. The binding table contains
input, module and reference digests and no scores.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis, general_kernel as kernel, general_terms
from whole import parameterized, strict_extension, strict_obstruction

HERE = Path(__file__).parent
BRIDGES = HERE / "strict_bridges"
CRITERION = "SourceContract.Matches"
FINAL = "checkedStrictSource"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def _unique(fields):
    obj = {}
    for key, value in fields:
        if key in obj:
            raise ValueError("Duplicate JSON key")
        obj[key] = value
    return obj


def registry():
    return json.loads((BRIDGES / "index.json").read_bytes(), object_pairs_hook=_unique)


def _bound(value, expected, what):
    if value != expected:
        raise ValueError("Binding mismatch: " + what)


def bind(pid, raw, original, record):
    if not re.fullmatch("P[0-9]{4}", pid) or len(raw) > 128000:
        raise ValueError("Expected a registered bounded submission")
    if not original or len(original) > 2_000_000:
        raise ValueError("A matching structured original is required")
    _bound(digest(raw), record["submission_sha256"], "submission")
    _bound(digest(original), record["original_sha256"], "structured original")
    doc = json.loads(raw, object_pairs_hook=_unique)
    source = json.loads(original, object_pairs_hook=_unique)
    _bound(doc["version"], record["version"], "model format")
    _bound(source["version"], "structured-math-1", "original format")
    rows = {r["id"]: r for r in source["formulas"]}
    if len(rows) != len(source["formulas"]):
        raise ValueError("Duplicate source row")
    used = {}
    for key in record.get("formula_ids", []):
        used[key] = digest(json.dumps(rows[key], sort_keys=True, ensure_ascii=False).encode())
    return doc, used


def _compile(work, compiler, name, data, audit, *, required=None):
    path = work / (name + ".lean")
    path.write_bytes(data)
    names = re.findall(r"(?m)^#print axioms ([\w.]+)$", data.decode())
    if required and required not in names:
        raise ValueError("Missing target " + required)
    log = basis.rows.run_lean(compiler, work, ["-j1", "-o", name + ".olean", path.name])
    if "sorryAx" in log or "declaration uses 'sorry'" in log:
        raise ValueError("Incomplete proof")
    basis.rows.audit(log, names)
    (work / (name + ".log")).write_bytes(log.encode())
    audit[name] = dict(theorems=names, log_sha256=digest(log.encode()))


def _trusted(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def bridge_modules(pid, spec):
    modules = spec["modules"]
    if not modules or "Manuscript" not in modules:
        raise ValueError("Missing source module")
    for name, pin in modules.items():
        if not re.fullmatch("[A-Za-z][A-Za-z0-9]*", name):
            raise ValueError("Invalid module")
        path = (BRIDGES / pid / (name + ".lean") if len(modules) > 1
                else BRIDGES / (pid + ".lean"))
        data = _trusted(path)
        _bound(digest(data), pin, "reviewed source module " + name)
        yield name, data


def _entry(pid, doc, spec, work, compiler, folder, interface, logs):
    refs = {f.name: digest(f.read_bytes()) for f in work.glob("*.lean")}
    _bound(refs, spec["reference_modules"], "public reference")
    if doc["version"] == "parameterized-math-1":
        parts = parameterized._compile(pid, doc)
        r = parts[0]
        r["compare_public"] = spec["compare_public"]
        src, names, lines = parameterized._module(parts, interface)
        _bound(digest(src), spec["source_sha256"], "compiled parameters")
        _compile(work, compiler, "Parameterized", src, logs)
        if logs["Parameterized"]["theorems"] != names:
            raise ValueError("Incomplete audit of compiled parameters")
        r.update(source_sha256=digest(src), reference_modules=refs,
                 public_pair_obligation="samePairs" in names,
                 source_lines_to_formula_index=lines)
        return r
    _bound(doc["version"], "whole-model-1", "closed model")
    compiled = general_terms.compile_model(doc, general_terms.contract(pid, folder))
    result = kernel.prepare_submission(pid, work, compiler, interface, compiled)
    if isinstance(result, dict):
        raise ValueError(result["reason"])
    _bound(digest((work / "InputContract.lean").read_bytes()),
           spec["input_contract_sha256"], "input contract")
    _bound(digest((work / "Submission.lean").read_bytes()),
           spec["source_sha256"], "compiled submission")
    return None


def target(scope):
    gold = "(@WholeReference.model)"
    if scope == "strict-family":
        keep = "(SourceContract.FamilyBinding " + gold + " FullCheck.actual)"
        term = ("fun h => FullCheck.rejected ((SourceContract.family_iff "
                + gold + " FullCheck.actual).mp h)")
    elif scope in ("projection-necessity", "manuscript-projection"):
        keep = "Manuscript.Preserves"
        term = "SourceContract.refute " + gold + " " + keep + " Manuscript.rejected"
    else:
        raise ValueError("No whole comparison for this scope")
    return ("import SourceContract\nimport Manuscript\n"
            "set_option autoImplicit false\n"
            "def comparison : Prop := SourceContract.Matches " + gold + " " + keep + "\n"
            "theorem " + FINAL + " : ¬ comparison :=\n  " + term +
            "\n#print axioms " + FINAL + "\n"
            "def checkedDecision : SourceContract.Certificate comparison := by\n"
            "  first | exact .equivalent " + FINAL + " | exact .different " + FINAL + "\n"
            "#print axioms checkedDecision\n"
            "#eval IO.println checkedDecision.label\n").encode()


def decision(log):
    lines = [s.strip() for s in log.splitlines() if s.startswith("strict-source:")]
    if len(lines) != 1 or lines[0] not in {"strict-source:different", "strict-source:equivalent"}:
        raise ValueError("Missing or ambiguous Lean decision")
    return lines[0].split(":", 1)[1]


def _prove(pid, spec, audit, work, compiler, logs):
    for name in ("StrictExtension", "SourceContract"):
        _compile(work, compiler, name, _trusted(HERE / (name + ".lean")), logs)
    if "modules" in spec:
        for name, data in bridge_modules(pid, spec):
            _compile(work, compiler, name, data, logs,
                     required="Manuscript.rejected" if name == "Manuscript" else None)
        scope = "manuscript-projection"
    else:
        if audit is None:
            raise ValueError("Missing typed model")
        witness = strict_extension.certify(work, work, compiler, audit)
        if witness is None or witness["scope"] != "typed-extension":
            error = work / "extension-error.log"
            raise ValueError(error.read_text()[:1200] if error.exists() else
                             "No verified whole-model obstruction")
        logs["CheckedStrictExtension"] = dict(theorems=witness["theorems"],
                                              log_sha256=witness["audit_sha256"])
        family = witness["obstruction"] == "pair"
        scope = "strict-family" if family else "projection-necessity"
        src = strict_obstruction.gate({**audit, "strict_extension": witness},
                                      (work / "Parameterized.lean").read_text(encoding="utf8"))
        if not family:
            src = src.replace("FullCheck", "Manuscript")
        _compile(work, compiler, "Manuscript", src.encode(), logs,
                 required="FullCheck.rejected" if family else "Manuscript.rejected")
    _compile(work, compiler, "CheckedSource", target(scope), logs, required=FINAL)
    if proof_limits.expired():
        raise ValueError("Proof deadline expired")
    verdict = decision((work / "CheckedSource.log").read_text(encoding="utf8"))
    # Necessity is sufficient to refute. It cannot establish a positive result.
    if scope != "strict-family" and verdict != "different":
        raise ValueError("A projection cannot prove full equivalence")
    return scope, verdict


def _verify(pid, raw, original, spec, lean, work):
    doc, used = bind(pid, raw, original, spec)
    if not lean:
        raise ValueError("Lean is required")
    folder = basis.rows.problem_dirs()[pid]
    state = basis.binding(pid, folder)
    cache = Path(os.getenv("RCO_WHOLE_CORE_CACHE") or work / "core")
    core = kernel._core(lean, cache)
    for file in kernel.CORE:
        name = file.with_suffix(".olean").name
        shutil.copyfile(core / name, work / name)
    interface = kernel._prepare(pid, folder, lean, work, state)
    if interface[0] != "WholeReference" or interface[-1] != {"fixed": "WholeReference.model p"}:
        raise ValueError("Expected a fixed public whole reference")
    compiler = basis.with_mathlib(lean)
    logs = {}
    audit = _entry(pid, doc, spec, work, compiler, folder, interface, logs)
    scope, verdict = _prove(pid, spec, audit, work, compiler, logs)
    modules = {f.name: digest(f.read_bytes()) for f in sorted(work.glob("*.lean"))}
    return dict(status="verified", criterion=CRITERION, theorem=FINAL, scope=scope, verdict=verdict,
                native_submission_score=False, source_formula_sha256=used,
                submission_sha256=digest(raw), original_sha256=digest(original),
                compiler=basis.rows.run_lean(compiler, work, ["--version"]).strip(),
                reference_modules=spec["reference_modules"], modules=modules,
                core_sources={f.name: digest(f.read_bytes()) for f in kernel.CORE},
                audits=logs, statement=target(scope).decode())


def evaluate(pid, raw, original, lean, interface="default", artifacts=None):
    """Run in a fresh workspace. Never use a prior receipt or an uploaded Lean module."""
    result = dict(problem=pid, mode="strict-source", interface=interface,
                  requested_interface=interface, criterion=CRITERION,
                  submission_sha256=digest(raw), original_sha256=digest(original or b""),
                  stage="certificate-replay-error", whole="unknown", strict_result="unknown",
                  automatic_check=dict(verdict="error", criterion=CRITERION))
    try:
        if interface != "default":
            raise ValueError("The installed source contracts require the default reference")
        spec = registry()[pid]
        with proof_limits.proof_window(), tempfile.TemporaryDirectory(prefix="source-contract-") as temp:
            work = Path(temp)
            proof = _verify(pid, raw, original, spec, lean, work)
            if artifacts is not None:
                out = Path(artifacts) / pid
                out.mkdir(parents=True, exist_ok=False)
                for f in work.iterdir():
                    if f.suffix in {".lean", ".log"} and f.is_file():
                        shutil.copyfile(f, out / f.name)
                for f in kernel.CORE:
                    shutil.copyfile(f, out / f.name)
        passed = proof["verdict"] == "equivalent"
        result.update(stage="lean", whole=proof["verdict"], strict_source=proof,
                      strict_result="correct" if passed else "not-passed",
                      certificate=("source-equivalence" if passed else "refutation-of-source-equivalence"),
                      automatic_check=dict(verdict="pass" if passed else "fail", criterion=CRITERION,
                                           reason="verified-source-comparison"))
    except (KeyError, ValueError, TypeError, OSError, RuntimeError, LookupError,
            RecursionError, subprocess.SubprocessError) as exc:
        result.update(reason=str(exc)[:2400], strict_source=dict(status="unverified"))
    return result
