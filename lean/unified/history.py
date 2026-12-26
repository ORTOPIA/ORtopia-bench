"""Check further R19 proofs against a fresh Submission.olean.

No attempt below grants credit for proving a property of a surrogate model.
The only trusted references are those prepared by the enclosing general kernel.
"""

from pathlib import Path
from hashlib import sha256
import re
import subprocess

import proof_limits
from whole import basis
from . import r10

ROOT = Path(__file__).with_name("historylib")
DIRECT = {"P0057", "P0465", "P0498", "P0504", "P0508"}
SHARED = {"P0092", "P0158", "P0278", "P0481", "P0488", "P0512"}
REFERENCE_ONLY = {"P0364"}
CASES = DIRECT | SHARED | REFERENCE_ONLY


def source(pid):
    if pid in SHARED:
        # Use the identical R10/R11 fragment only once per deployment.
        _, sign, src, _ = next(r10._patch(pid, "WholeReference.model p"))
        if sign != "different":
            raise ValueError("expected a refutation")
        return (
            src
            + """
theorem checkedDifference : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  R10CheckedClaim
#print axioms checkedDifference
"""
        )
    if pid in DIRECT or pid in REFERENCE_ONLY:
        return (ROOT / (pid + ".lean")).read_text(encoding="utf8")
    return None


def check_ready(pid, work, compiler):
    """A failed tactic returns None; reference-only branches are diagnostics."""
    if pid not in CASES or proof_limits.expired():
        return None
    try:
        src = source(pid)
        if not src or r10.REJECT.search(re.sub(r"--[^\n]*", "", src)):
            return None
        names = re.findall(r"(?m)^#print axioms ([^\s]+)", src)
        if not names or (pid not in REFERENCE_ONLY and "checkedDifference" not in names):
            return None
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
        proof_limits.mark_phase("historical-separation")
        with proof_limits.attempt_window(300):
            log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
            basis.rows.audit(log, names)
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return None
    proof = dict(
        route="history",
        theorems=names,
        source_sha256=sha256(src.encode()).hexdigest(),
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        log_sha256=sha256(log.encode()).hexdigest(),
    )
    if pid in REFERENCE_ONLY:
        proof.update(status="reference-lemma-only", applies_to_submission=False)
        return dict(
            problem=pid,
            stage="lean",
            whole="unknown",
            business_status="requires-review",
            specialized=[proof],
            criterion="lean-plan-1",
            scope="reference-lemma-only",
        )
    status = "counterexample-needs-review"
    if "referenceGap" in names:
        status = "separated-cost"
    elif "referenceFeasibleOnly" in names or (pid == "P0481" and "effective" in names):
        status = "separated-feasibility"
    proof.update(
        status=status,
        criterion="¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p))",
    )
    return dict(
        problem=pid,
        stage="lean",
        whole="different",
        strict_result="not-passed",
        criterion="lean-plan-1",
        scope="reference-only",
        certificate="refutation-of-whole-equivalence",
        business_status=status,
        effective_check={"fixed": proof},
    )
