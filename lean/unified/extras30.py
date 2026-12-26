"""Specialized live proofs for the relief epigraph and stochastic inventory.

The independent numerical witnesses are replaced by universal identities.
Only audited row and value statements about the current submission count.
"""

from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis
from .late_adapter import _read
from . import direct30

ROOT = Path(__file__).resolve().with_name("extras30")
PIN = "1e84b7022d2640ee79de73b05f34a7d55e4e91f420e19ada5530ecf49da90033"


@lru_cache(maxsize=1)
def _index():
    return json.loads(_read(ROOT / "manifest.json", PIN))


def routes():
    """List the historical families sharing each live, typed port."""
    return {key: list(entry["rounds"]) for key, entry in _index()["cases"].items()}


def _source(pid):
    index = _index()
    case = index["cases"][pid]
    link = _read(direct30.ROOT / "Link.lean", index["link"]).decode()
    body = _read(ROOT / (pid + ".lean"), case["sha256"]).decode()
    targets = ["Extras30." + k for k in case["targets"] + ["liveRows", "liveScore", "liveGraph"]]
    link = link.replace("{{row_defs}}", "model,")
    src = direct30.HEADER + direct30.INTRO + body + "\n" + link + "\n"
    src = src.replace("Direct30", "Extras30")
    return src + "".join("#print axioms " + k + "\n" for k in targets), targets


def _verify(pid, work, compiler):
    src, targets = _source(pid)
    proof_limits.mark_phase("extras30")
    log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
    basis.rows.audit(log, targets)
    states = re.findall(r"(?m)^Pilot\.Status\.(equivalent|unknown)\s*$", log)
    if len(states) != 3:
        raise ValueError("Invalid or ambiguous local proof status")
    proved = [name for name, status in zip(("feasible-rows", "objective-values"), states)
              if status == "equivalent"]
    if not proved or proof_limits.expired():
        return None
    whole = states[-1] == "equivalent"
    if whole and len(proved) != 2:
        raise ValueError("Missing graph premises")
    case = _index()["cases"][pid]
    used = [name for name, status in zip(targets[-3:], states) if status == "equivalent"]
    evidence = dict(
        route="extras30", scope="current-reference-graph" if whole else "component-only",
        status="equivalent" if whole else "specialized-theorem-only",
        whole_verdict=whole, components=proved, proof_sources=case["rounds"],
        theorems=used, audited=targets, reference_lemmas=targets[:-3],
        source_sha256=sha256(src.encode()).hexdigest(),
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
        audit_sha256=sha256(log.encode()).hexdigest(),
    )
    if not whole:
        return {"specialized": [evidence]}
    return dict(problem=pid, stage="lean", whole="equivalent", criterion="lean-plan-1",
                scope="reference-only", business_status="equivalent",
                certificate="universal-whole-equivalence", effective_check={"fixed": evidence},
                proof_route="extras30")


def check_ready(pid, work, compiler):
    """Only for a fresh current build of the default WholeReference contract."""
    if pid not in routes() or proof_limits.expired():
        return None
    work = Path(work)
    if not all((work / (n + ext)).is_file() for n in ("WholeReference", "Submission")
               for ext in (".olean", ".lean")):
        return None
    try:
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
        with proof_limits.attempt_window(140):
            return _verify(pid, work, compiler)
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return None

