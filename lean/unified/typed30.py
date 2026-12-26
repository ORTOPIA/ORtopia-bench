"""Live P0503 Bellman and deadline proofs using the R26 integer-time lemma."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis
from .late_adapter import _read
from . import direct30

ROOT = Path(__file__).resolve().parent
SOURCE = "0e090d6adf70105c76cf2f99a2e37e924eafd72129fb0eb98c3b4603ea40f859"
PIN = "b7424a08b04316ae4717d3d6f11bf73d4a8724f63c85e505d29c3eda058d51d1"


def routes():
    return {"P0503": ["r26"]}


def _source():
    # Reuse only the archived closed theorem; no Data, Hist, or model declaration.
    text = _read(ROOT / "late/r26/P0503/Search.lean", SOURCE).decode("utf-8-sig")
    lemma = text[text.index("theorem deadline ") : text.index("def cost ")]
    body = _read(ROOT / "typed30/P0503.lean", PIN).decode()
    targets = [
        "Typed30." + k
        for k in ("deadline", "terminal", "bellman", "accepted", "feasible", "checked")
    ]
    src = direct30.HEADER + direct30.INTRO.replace("Direct30", "Typed30")
    src += lemma + "\n" + body + "\n"
    return src + "".join("#print axioms " + k + "\n" for k in targets), targets


def _verify(work, compiler):
    src, targets = _source()
    proof_limits.mark_phase("typed30-deadline")
    log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
    basis.rows.audit(log, targets)
    states = re.findall(r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", log)
    if len(states) != 1 or states[0] == "unknown" or proof_limits.expired():
        return None
    positive = states[0] == "equivalent"
    evidence = dict(
        route="typed30",
        scope="current-reference-graph",
        status=states[0],
        theorem="Typed30.checked",
        audited=targets,
        source_sha256=sha256(src.encode()).hexdigest(),
        proof_sources=["r26"],
        lemma="Search503.deadline",
        archive_sha256=SOURCE,
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
        audit_sha256=sha256(log.encode()).hexdigest(),
    )
    if not positive:
        evidence.update(witness_input="Typed30.network", witness_plan="Typed30.policy")
    return dict(
        problem="P0503",
        stage="lean",
        whole=states[0],
        criterion="lean-plan-1",
        scope="reference-only",
        effective_check={"fixed": evidence},
        proof_route="typed30",
        business_status="equivalent" if positive else "counterexample-needs-review",
        certificate=(
            "universal-whole-equivalence" if positive else "refutation-of-whole-equivalence"
        ),
    )


def check_ready(pid, work, compiler):
    """Use the current compiled default model only. Unknown is never a rejection."""
    if pid not in routes() or proof_limits.expired():
        return None
    work = Path(work)
    if not all(
        (work / (n + ext)).is_file()
        for n in ("WholeReference", "Submission")
        for ext in (".olean", ".lean")
    ):
        return None
    try:
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
        with proof_limits.attempt_window(110):
            return _verify(work, compiler)
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return None

