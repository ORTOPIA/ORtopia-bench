"""Kernel replay of reviewed *partial* manuscript evidence.

The proof links to a pinned reference and a formal fragment. A human has
identified that fragment in the frozen source and may also have restricted
the domain or made a particular completion. Those links are not Lean proofs
of an end-to-end translation. Never change a graph or statement score here.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import proof_limits
from whole import basis

ROOT = Path(__file__).resolve().parent / "partial51"
REPO = ROOT.parents[2]
PIN = "8b67c8f117cd2962811a6072da306274e1b40f38a1b97104a5098cd0ba310cbf"


def digest(data):
    return sha256(data).hexdigest()


def registry():
    data = (ROOT / "index.json").read_bytes()
    if digest(data) != PIN:
        raise ValueError("partial evidence index changed")
    return json.loads(data)


def _load(item):
    """Read once and compile exactly the bytes that passed integrity checks."""
    path = (REPO / item["file"]).resolve()
    if not path.is_relative_to(REPO) or path.suffix != ".lean":
        raise ValueError("invalid partial proof source")
    raw = path.read_bytes()
    if digest(raw) != item["sha256"]:
        raise ValueError("changed partial proof or reference: " + item["file"])
    return path.name, raw


def _audit(log, names):
    if "sorryAx" in log or "uses 'sorry'" in log:
        raise ValueError("incomplete partial proof")
    basis.rows.audit(log, names)
    result = {}
    for name in names:
        pat = re.escape("'" + name + "'") + (
            r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
        found = re.findall(pat, log)
        axioms = {a.strip() for a in found[0].split(",") if a.strip()}
        if axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("untrusted partial proof")
        result[name] = sorted(axioms)
    return result


def _replay(lean, core, entry):
    # A fresh, private build with no reused submission .oleans. Compile the
    # reference that the lemma actually uses (default, r20 or repair9).
    compiler = (lean if isinstance(lean, basis.rows.LeanWithImports)
                else basis.with_mathlib(lean))
    files = core + entry["refs"] + entry["proofs"]
    inputs = [_load(item) for item in files]
    if len({name for name, _ in inputs}) != len(inputs):
        raise ValueError("module shadowing")
    modules = []
    with TemporaryDirectory(prefix="ortopia-partial-") as tmp:
        work = Path(tmp)
        for item, (name, raw) in zip(files, inputs):
            (work / name).write_bytes(raw)
            args = ["-Dlinter.unusedVariables=false", "-DmaxRecDepth=4500",
                    "-o", Path(name).with_suffix(".olean").name, name]
            log = basis.rows.run_lean(compiler, work, args)
            if "theorems" in item:
                names = item["theorems"]
                modules.append({**item, "axioms": _audit(log, names),
                                "audit_sha256": digest(log.encode())})
    return modules


def apply(pid, raw: bytes, lean, receipt: dict, timeout=3600) -> dict:
    """Attach a separate audit for the exact source, never a cached verdict.

    raw is the original file, or the exact original bytes extracted from a
    separately checked wrapper. A JSON reserialization cannot inherit proofs.
    """
    if receipt.get("problem") != pid:
        return receipt
    source = digest(raw)
    prior = proof_limits.current_phase()
    try:
        index = registry()
        entry = index["entries"].get(pid)
        if not entry:
            return receipt
        audit = dict(status="unverified", scoring=False, original_sha256=source,
                     registry_sha256=PIN, whole_model_proved=False,
                     formal_scope="installed-lemmas-only",
                     link_to_manuscript="human-review")
        receipt["partial_check"] = audit
        if source != entry["original_sha256"]:
            audit.update(status="not-applicable", reason="different-source")
            return receipt
        audit.update(reference_interface=entry["reference_interface"],
                     reference_sha256=entry["refs"][-1]["sha256"],
                     refs=entry["refs"], core=index["core"])
        if not lean:
            audit["reason"] = "lean-unavailable"
            return receipt
        if timeout <= 0 or proof_limits.expired():
            audit["reason"] = "timeout"
            return receipt
        proof_limits.mark_phase("partial-manuscript-audit")
        with proof_limits.attempt_window(timeout):
            modules = _replay(lean, index["core"], entry)
        audit.update(status="proved", modules=modules, kind=entry["kind"],
                     review=entry["review"], audited=True)
    except subprocess.TimeoutExpired:
        receipt["partial_check"].update(reason="timeout")
    except (OSError, ValueError, RuntimeError, KeyError, TypeError) as exc:
        receipt["partial_check"] = dict(
            status="unverified", scoring=False, original_sha256=source,
            reason="failed-replay", detail=str(exc)[:1000])
    finally:
        proof_limits.mark_phase(prior)
    return receipt
