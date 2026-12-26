"""Indexed travel obligations and boundary separations under the public reference."""

from pathlib import Path
from hashlib import sha256
import subprocess

import proof_limits
from whole import basis

ROOT = Path(__file__).resolve().with_name("rail30")
CASES = {
    "P0123": ("indexAdmitted", "indexFeasible", "indexed", "impossible", "separation"),
    "P0270": ("indexAdmitted", "indexed", "offered", "separation"),
}
DETAIL = {
    "P0123": "The public contract admits a negative net segment duration after train-specific braking savings. The reference has a timetable. Every submitted lift is infeasible. This witness requires that public boundary.",
    "P0270": "Two idle buses have different speed bounds and no passengers. The submitted public waiting bound can be negative. The reference requires a nonnegative bound even on this boundary.",
}


def source(pid):
    names = ["Rail" + pid + "." + n for n in CASES[pid]]
    text = (ROOT / (pid + ".lean")).read_text(encoding="utf8")
    return text + "".join("#print axioms " + name + "\n" for name in names), names


def check_ready(pid, work, compiler):
    if pid not in CASES or proof_limits.expired():
        return None
    try:
        with proof_limits.attempt_window(150):
            proof_limits.mark_phase("indexed-transport-" + pid)
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            src, names = source(pid)
            out = basis.rows.run_lean(compiler, work, ["--stdin"], src)
            basis.rows.audit(out, names)
            if proof_limits.expired():
                return None
            submission = sha256((work / "Submission.lean").read_bytes()).hexdigest()
            reference = sha256((work / "WholeReference.lean").read_bytes()).hexdigest()
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
        return None

    status = "separated-feasibility" if pid == "P0123" else "counterexample-needs-review"
    evidence = dict(
        route="indexed-transport",
        status=status,
        scope="reference-only",
        criterion="¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q))",
        detail=DETAIL[pid],
        theorems=names,
        source_sha256=sha256(src.encode()).hexdigest(),
        compiled_submission_sha256=submission,
        reference_sha256=reference,
        audit_sha256=sha256(out.encode()).hexdigest(),
    )
    return dict(
        problem=pid,
        stage="lean",
        whole="different",
        criterion="lean-plan-1",
        scope="reference-only",
        certificate="refutation-of-whole-equivalence",
        business_status=status,
        strict_result="not-passed",
        proof_route="indexed-transport",
        strict_check=evidence,
        effective_check={"fixed": evidence},
    )
