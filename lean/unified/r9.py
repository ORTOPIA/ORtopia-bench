"""Kernel-checked semantic lifts for typed whole models.

No historic answers are read. A signature specifies a theorem to prove, not
whether the current model satisfies it. The enclosing referee owns the clock.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import proof_limits
from whole import basis, general_kernel as kernel, general_terms, graph_arithmetic
from whole import transfer_extensions
from whole.effective_search import GOLD

BASE = Path(__file__).resolve().with_name("r9_proofs")
_SIGNATURES = "5c9e5a7848035a4298141c8548b6ebdda9a371e9cbca80592b3395644526ac4b"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _specs():
    raw = (BASE / "signatures.json").read_bytes().replace(b"\r\n", b"\n")
    if digest(raw) != _SIGNATURES:
        raise ValueError("Changed R9 theorem signatures")
    return json.loads(raw)


def supported():
    return frozenset(_specs())


def compile_sources(case, data, folder):
    import judge

    doc = judge.unpack(data)
    model = general_terms.compile_model(doc, general_terms.contract(case, folder))
    if model.get("dispatch_trace"):
        raise ValueError("Dispatches are not covered by the semantic lifts")
    options = (
        "set_option linter.unnecessarySeqFocus false\n"
        "set_option linter.unreachableTactic false\n" + kernel.OPTIONS
    )
    imports = model.get("imports", [])
    headers = dict.fromkeys(["WholeReference", "Pilot", "Reformulation", *imports])
    contract = (
        "".join("import " + name + "\n" for name in headers)
        + options
        + (
            "abbrev GParam := WholeReference.Parameter\n"
            "abbrev GInput := WholeReference.Input\n"
            "abbrev GPlan := WholeReference.Plan\n"
            "abbrev GValue (p : GParam) := WholeReference.Value p\nend\n"
        )
    )
    submission = "import InputContract\n" + options
    if "Mathlib.Algebra.BigOperators.Fin" in imports:
        submission += "open scoped BigOperators\n"
    guards = kernel._domain_guards(model, {"fixed": "WholeReference.model p"})
    if guards:
        submission = "import GraphTransfer\n" + submission + guards
    submission += kernel._model(model) + "end\n"
    return contract, submission, options


def theorem_source(pid, spec, options):
    proof = (BASE / (pid + ".lean")).read_bytes()
    if digest(proof) != spec["proof"] and digest(proof.replace(b"\r\n", b"\n")) != spec["proof"]:
        raise ValueError("Changed R9 proof source")
    fragment = proof.decode("utf-8-sig")
    if re.search(r"\b(sorry|admit|axiom|unsafe|opaque|implemented_by|native_decide)\b", fragment):
        raise ValueError("Unreviewed proof operation")
    imports = (
        *transfer_extensions.alternatives(pid)[0],
        *graph_arithmetic.IMPORTS,
        *re.findall(r"^-- import ([A-Za-z0-9_.]+)", fragment, re.M),
    )
    prefix = "".join("import " + i + "\n" for i in dict.fromkeys(imports))
    prefix += "import PlanGraph\nimport GraphTransfer\nimport Submission\n" + options
    names = re.findall(r"^#print axioms (\S+)", fragment, re.M)
    if (
        names != spec["audit"]
        or "effective" not in names
        or fragment.count("\ntheorem effective ") != 1
    ):
        raise ValueError("Missing or ambiguous R9 theorem")
    # The kernel must accept the advertised type, even if the proof body
    # would elaborate at some weaker proposition.
    typed = "example " + spec["statement"] + " := effective " + spec["args"] + "\n"
    idx = fragment.rindex("\nend\n#print axioms ")
    fragment = fragment[:idx] + "\n" + typed + fragment[idx:]
    # RegularVersion.output replaces the observation map with a canonical
    # version. Require the caller's public observation to be the control
    # itself before applying this decoder.
    if pid == "P0506":
        prefix += (
            "theorem observationBeforeCompletion (p : GParam) (d : GInput p) "
            "(x : GPlan p) : (submitted p).observe d x = x := rfl\n"
            "#print axioms observationBeforeCompletion\n"
        )
        names.append("observationBeforeCompletion")
    return prefix + GOLD + "WholeReference.model p\n" + fragment + "\n#check effective\n", names


def _run(pid, spec, folder, raw, lean, work):
    proof_limits.mark_phase("r9-compile")
    contract, sub, options = compile_sources(pid, raw, folder)
    compiler = basis.with_mathlib(lean)
    common = kernel._core(lean, Path(os.environ.get("RCO_WHOLE_CORE_CACHE") or work / "core"))
    for f in kernel.CORE:
        name = f.with_suffix(".olean").name
        shutil.copyfile(common / name, work / name)
    proof_limits.mark_phase("r9-reference")
    kernel._prepare(pid, folder, lean, work, "paper-reference")
    for module, code in [("InputContract", contract), ("Submission", sub)]:
        proof_limits.mark_phase("r9-" + module)
        (work / (module + ".lean")).write_bytes(code.encode())
        log = basis.rows.run_lean(compiler, work, ["-o", module + ".olean", module + ".lean"])
    return _prove(pid, spec, work, compiler, sub, options)


def _prove(pid, spec, work, compiler, sub, options):
    source, names = theorem_source(pid, spec, options)
    proof_limits.mark_phase("r9-semantic")
    (work / "Semantic.lean").write_bytes(source.encode())
    log = basis.rows.run_lean(compiler, work, ["-o", "Semantic.olean", "Semantic.lean"])
    basis.rows.audit(log, names)
    lines = re.findall(r"^effective\b.*\Z", log, flags=re.S | re.M)
    goal = re.search(r":\s*(¬\s*)?PlanGraph\.Equivalent\b", lines[0]) if len(lines) == 1 else None
    if not goal or proof_limits.expired():
        return None
    negative = bool(goal[1])
    # The negated theorem is a strict public-interface witness. An alternative
    # completion of null events can change its business interpretation.
    if negative and not spec["statement"].startswith(": ¬ PlanGraph.Equivalent (gold "):
        return None
    status = "counterexample-needs-review" if negative else "equivalent-under-interpretation"
    fixed = dict(
        status=status,
        criterion="PlanGraph.Equivalent",
        proof="unified/r9_proofs/" + pid + ".lean",
        scope=spec["scope"],
        theorems=names,
        theorem_type=lines[0].strip(),
        interpreted=not negative,
        source_sha256=digest(source.encode()),
        compiled_submission_sha256=digest(sub.encode()),
        audit_sha256=digest(log.encode()),
    )
    return dict(
        problem=pid,
        stage="lean",
        whole="different" if negative else "unknown",
        strict_result="not-passed" if negative else "unknown",
        business_status=status,
        effective_check={"fixed": fixed},
        scope="strict-public-interface" if negative else "interpreted-public-model",
        criterion="lean-plan-1",
        proof_timeout_seconds=proof_limits.PROOF_SECONDS,
        certificate=(
            "refutation-of-whole-equivalence" if negative else "interpreted-plan-equivalence"
        ),
    )


def check(pid, raw, lean):
    """Return a newly checked semantic certificate or None for ordinary fallback."""
    spec = _specs().get(pid)
    if not spec or not lean or proof_limits.expired():
        return None
    import judge

    validated = judge.validate_submission(pid, raw)
    if validated["stage"] != "valid-syntax" or validated.get("format") != "whole-model-1":
        return None
    folder = basis.rows.problem_dirs()[pid]
    if basis.binding(pid, folder) != "paper-reference":
        return None
    if json.loads((folder / "lean/WholeReference.lock.json").read_bytes()) != spec["reference"]:
        return None
    executable = str(Path(shutil.which(str(lean)) or str(lean)).resolve())
    from whole.public_model import _toolchain_version

    if "version 4.8.0," not in _toolchain_version(executable, Path(executable).stat().st_mtime_ns):
        return None
    with tempfile.TemporaryDirectory(prefix="ortopia-r9-") as tmp:
        try:
            result = _run(pid, spec, folder, raw, executable, Path(tmp))
        except ValueError:
            # A tactic failure says nothing about a different submission.
            return None
    if result:
        return {**validated, **result}
    return None


def check_ready(pid, work, compiler):
    """Use the trusted reference and current Submission.olean built by _one."""
    spec = _specs().get(pid)
    if not spec or proof_limits.expired():
        return None
    folder = basis.rows.problem_dirs()[pid]
    if (
        basis.binding(pid, folder) != "paper-reference"
        or json.loads((folder / "lean/WholeReference.lock.json").read_bytes()) != spec["reference"]
    ):
        return None
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    options = (
        "set_option linter.unnecessarySeqFocus false\n"
        "set_option linter.unreachableTactic false\n" + kernel.OPTIONS
    )
    sub = (work / "Submission.lean").read_text(encoding="utf-8")
    # A submission may be strictly equivalent even when the historical proof
    # required an interpretation. Check that stronger proposition separately.
    from whole import reviewed_proofs

    strict = None
    if not reviewed_proofs.replay_first():
        proof_limits.mark_phase("r9-strict")
        source = "import PlanGraph\nimport GraphTransfer\nimport Submission\n" + options
        source += kernel._find(
            pid, "WholeReference.model p", ["WholeReference.model"], mathlib=True, extended=False
        )
        with proof_limits.attempt_window(45):
            status, _, issue = kernel._proof_result(compiler, work, source)
        if status in ("equivalent", "different") and not issue:
            strict = dict(
                status=status,
                criterion="PlanGraph.Equivalent",
                theorems=["finding"],
                source_sha256=digest(source.encode()),
                compiled_submission_sha256=digest(sub.encode()),
                scope="strict-public-interface",
            )
        if strict and status == "equivalent":
            return dict(
                problem=pid,
                stage="lean",
                whole=status,
                business_status=status,
                proof_route="r9-strict",
                effective_check={"fixed": strict},
                certificate="universal-whole-equivalence",
            )
    try:
        semantic = _prove(pid, spec, work, compiler, sub, options)
        if semantic and strict and strict["status"] == "different":
            # Equivalence of the interpreted models cannot erase a proved
            # difference on the unmodified public reference. Keep both scopes.
            semantic["strict_check"] = strict
            if semantic.get("whole") == "unknown":
                semantic["interpretation_certificate"] = semantic.get("certificate")
                semantic.update(whole="different", strict_result="not-passed",
                                certificate="refutation-of-whole-equivalence",
                                scope="strict-public-interface")
        return semantic
    except ValueError:
        # A different public observation or a different model may need a
        # fresh certificate. Let the ordinary checker search for it.
        return None
