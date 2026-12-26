"""Replay applicable R10 extensions on freshly compiled models.

All proof branches run in the referee's current work directory. No branch
uses a historical result, an old submitted module, or a contestant tactic.
An exhausted search or failed script does not establish a model difference.
"""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import time

import proof_limits
from whole import basis, general_kernel, graph_arithmetic, transfer_extensions
from whole.effective_search import GOLD
from .r10lib import arithmetic as real, focused, instances, parts, portfolio, routes

LIB = Path(__file__).with_name("r10lib")
CLAIM = "(∀ p, PlanGraph.Equivalent (gold p) (submitted p))"
REJECT = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b")


def _digest(text):
    return sha256(text.encode("utf8")).hexdigest()


def _prefix(pid, gold):
    extra = transfer_extensions.alternatives(pid)[0]
    libraries = []
    if pid in {"P0440", "P0455", "P0446"}:
        libraries.append("Mathlib.MeasureTheory.Integral.SetIntegral")
    if pid in {"P0490", "P0455", "P0487", "P0446"}:
        libraries.append("Mathlib.MeasureTheory.Measure.Dirac")
    modules = dict.fromkeys(
        (*extra, *libraries, *graph_arithmetic.IMPORTS, "PlanGraph", "GraphTransfer", "Submission")
    )
    imports = "".join("import " + m + "\n" for m in modules)
    return (
        imports + "set_option linter.unnecessarySeqFocus false\n"
        "set_option linter.unreachableTactic false\n"
        + general_kernel.OPTIONS
        + "set_option maxRecDepth 6400\n"
        + GOLD
        + gold
        + "\n"
    )


def _pin(source, status, proof="fullClaim"):
    """Make the kernel check the exact proposition again, including its polarity."""
    target = ("¬ " if status == "different" else "") + CLAIM
    return (
        source
        + "\ntheorem R10CheckedClaim : "
        + target
        + " := "
        + proof
        + "\n#print axioms R10CheckedClaim\n"
    )


def _patch(pid, gold):
    if gold == "WholeReference.model p":
        attached = LIB / "r11" / (pid + ".lean")
        if attached.is_file():
            src = attached.read_text(encoding="utf8")
            # These attachments end with a theorem whose type is checked on
            # WholeReference.model and the current submitted declaration.
            conclusion = re.search(
                r"(?m)^theorem R10CheckedClaim : (¬ )?\(∀ p, PlanGraph\.Equivalent "
                r"\(WholeReference\.model p\) \(submitted p\)\) :=",
                src,
            )
            if conclusion:
                status = "different" if conclusion[1] else "equivalent"
                yield "r11-recheck", status, src, 180
    file = LIB / (pid + ".lean")
    if not file.is_file():
        return
    fragment = file.read_text(encoding="utf-8-sig")
    src = _prefix(pid, gold) + fragment
    if pid == "P0047":
        # The unrestricted equality fails at a zero-passenger, zero-time loop.
        # Do not accept the separate theorem requiring positive times.
        yield "boundary", "different", _pin(
            src, "different", "fun h => Boundary47.zeroCase (h _)"
        ), 160
    else:
        neg = re.search(r"(?m)^theorem fullClaim\s*:\s*¬", fragment)
        status = "different" if neg else "equivalent"
        yield "specialized", status, _pin(src, status), 150


def _probe_sources(pid, gold, work):
    ref = "AllocationVariants" if pid == "P0462" else "WholeReference"
    fields = (work / (ref + ".lean")).read_text(encoding="utf-8-sig")
    fields = re.sub(r"--[^\n]+", "", fields)
    from . import witnesses, field_trials

    extra = [work / key for key in ("SelectedModel.lean", "BoundaryVariants.lean")]
    records = fields + "".join(
        "\n" + re.sub(r"--[^\n]+", "", path.read_text(encoding="utf-8-sig"))
        for path in extra
        if path.is_file()
    )
    prefix = _prefix(pid, gold)
    if pid == "P0475":
        prefix = "import Mathlib.Algebra.Order.BigOperators.Group.Finset\n" + prefix
    for name, trial in field_trials.trials(pid, records):
        mode = "equivalent" if name == "symbolic-transfer" else "probe"
        if mode == "equivalent":
            # Type-check the declaration at the live pair. Printing an
            # unrelated theorem, even one with the same name, has no effect.
            trial += (
                "\ntheorem symbolicLive : "
                + CLAIM
                + " := R10CheckedClaim\n#print axioms symbolicLive\n"
            )
        yield name, mode, prefix + "open scoped BigOperators\n" + trial + "end\n", 120
    for name, trial in witnesses.trials(pid, fields):
        source = _prefix(pid, gold) + "open scoped BigOperators\n" + trial + "end\n"
        yield name, "probe", source, 50
    for seeds in [(0, 1), (2,) if pid in focused.options else (2, 3)]:
        source = _prefix(pid, gold) + "open scoped BigOperators\n"
        for seed in seeds:
            block = instances.test(pid, fields, seed, None)
            source += focused.focus(pid, block) if seed > 1 else block
        expanded = source.replace(
            "    · norm_num [x,a,z,p,trial,Option.get,gold, submitted,",
            "    · try unfold gold\n      try unfold "
            + ref
            + ".model\n      try unfold submitted\n"
            "      try dsimp only\n      norm_num [x,a,z,p,trial,Option.get,gold, submitted,",
        )
        yield "field-probe-" + str(seeds[0]), "probe", expanded + "end\n", 55


def _candidates(pid, gold, work):
    yield from _patch(pid, gold)
    yield from _probe_sources(pid, gold, work)
    for name, src in routes.branches(pid, _prefix, gold):
        status = "different" if name.startswith("Negative") else "equivalent"
        yield "isolate-" + name, status, _pin(src, status), 40
    body, _ = parts.values(pid, work)
    yield "transfers", "equivalent", _pin(_prefix(pid, gold) + body, "equivalent"), 70
    for mode in ("wide", "broad", "cross"):
        for name, src in portfolio.variants(pid, _prefix, gold, mode):
            yield mode + "-" + name, "equivalent", _pin(src, "equivalent"), 55


def _attempt(pid, compiler, work, source, mode, limit, record):
    if REJECT.search(re.sub(r"--[^\n]*", "", source)):
        record["state"] = "untrusted-term"
        return "unknown"
    names = re.findall(r"(?m)^#print axioms ([^\s]+)", source)
    if not names or (mode != "probe" and "R10CheckedClaim" not in names):
        raise ValueError("R10 certificate audit missing")
    with proof_limits.attempt_window(limit):
        log = basis.rows.run_lean(compiler, work, ["--stdin"], source)
        basis.rows.audit(log, names)
    record.update(theorems=names, log_sha256=_digest(log))
    if mode != "probe":
        return mode
    seeds = [int(i) for i in re.findall(r"(?m)^namespace Test(\d+)$", source)]
    admitted = re.findall(r"(?m)^(true|false)$", log)
    status = re.findall(r"(?m)^(?:Pilot\.)?Status\.(\w+)$", log)
    if not seeds or len(admitted) != len(seeds) or len(status) != len(seeds):
        raise ValueError("Missing or ambiguous R10 probe report")
    record["admitted"] = [s for s, a in zip(seeds, admitted) if a == "true"]
    record["refuted"] = [
        s for s, a, v in zip(seeds, admitted, status) if a == "true" and v == "different"
    ]
    return "different" if record["refuted"] else "unknown"


def search(pid, work, compiler, interface, compiled, rule, gold):
    """Bounded additional whole-graph attempts. Called inside general_kernel._one."""
    meta = {"attempts": []}
    if (
        interface[0] not in ("WholeReference", "AllocationVariants")
        or interface[5].get(rule) != gold
    ):
        return "unknown", dict(meta, skipped="unsupported interface")
    if not isinstance(compiler, basis.rows.LeanWithImports):
        try:
            compiler = basis.with_mathlib(compiler)
        except (RuntimeError, OSError, ValueError):
            return "unknown", dict(meta, skipped="requires Mathlib")
    seen = set()
    try:
        remaining = proof_limits.timeout_seconds()
        with proof_limits.attempt_window(min(420, remaining * 0.35)):
            for tag, mode, src, seconds in _candidates(pid, gold, work):
                if proof_limits.expired():
                    meta["exhausted"] = True
                    break
                digest = _digest(src)
                if digest in seen:
                    continue
                seen.add(digest)
                proof_limits.mark_phase("r10-" + tag)
                start = time.monotonic()
                record = {"method": tag, "source_sha256": digest}
                meta["attempts"].append(record)
                try:
                    verdict = _attempt(pid, compiler, work, src, mode, seconds, record)
                    record.setdefault("state", verdict)
                    if verdict != "unknown":
                        return verdict, meta
                except subprocess.TimeoutExpired:
                    record["state"] = "timeout"
                except (ValueError, OSError) as exc:
                    record.update(state="not-proved", issue=str(exc)[:240])
                finally:
                    record["seconds"] = round(time.monotonic() - start, 3)
    except (
        ValueError,
        RuntimeError,
        KeyError,
        IndexError,
        TypeError,
        OSError,
        subprocess.TimeoutExpired,
    ) as exc:
        meta["issue"] = str(exc)[:240]
    return "unknown", meta


def specialize(pid, compiler, work, proof, base):
    """Prove the abstract arithmetic premises on ℝ. Keep whole scoped to all rings."""
    if pid not in real.dims or proof_limits.expired():
        return
    names = ["sum_standard", "ordered", "effective"]
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(125):
            proof_limits.mark_phase("r10-real")
            from . import real36
            complete = pid in real36.supported() and "normalized_sha256" in base
            src = real36.source(pid) if complete else real.proof(pid)
            if complete:
                names.extend(real36.TARGETS)
            (work / "R8.lean").write_text(proof, encoding="utf8")
            log = basis.rows.run_lean(compiler, work, ["-o", "R8.olean", "R8.lean"])
            basis.rows.audit(log, ["whole", "onUsualArithmetic"])
            if '"arithmetic-certified"' not in log.splitlines():
                return
            ml = (
                compiler
                if isinstance(compiler, basis.rows.LeanWithImports)
                else basis.with_mathlib(compiler)
            )
            out = basis.rows.run_lean(ml, work, ["--stdin"], src)
            basis.rows.audit(out, names)
    except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        base["real_specialization"] = {"status": "unknown", "issue": str(exc)[:240]}
    else:
        evidence = dict(
            status="equivalent-real",
            criterion="PlanGraph.Equivalent",
            theorems=names,
            scope="real scalar domain, all dimensions",
            source_sha256=_digest(src),
            candidate_proof_sha256=_digest(proof),
            log_sha256=_digest(out),
        )
        if complete:
            evidence.update(real36.binding(pid, work, base))
        base["real_specialization"] = evidence
        if not base.get("effective_check"):
            base["business_status"] = evidence["status"]
            base["effective_check"] = {"fixed": evidence}
    finally:
        proof_limits.mark_phase(phase)
