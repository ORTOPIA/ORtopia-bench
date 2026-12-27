"""Live model separation with exact legal inputs and public outputs.

Each proof closes a negative whole-model theorem on the current reference and
submission. An inapplicable witness, a failed tactic or an expired proof window
cannot supply a verdict. A difference in public plans is scoped to the declared
observation map. It may still admit an independent business re-encoding.
"""

from hashlib import sha256
from pathlib import Path
import subprocess
import proof_limits
from whole import basis

ROOT = Path(__file__).with_suffix("")
CASES = {
    "P0071": ("r27", "repeated-sector-entries", ("admitted", "offered", "separate")),
    "P0081": ("r27", "closed-request-cycle", ("admitted", "send", "recv", "offered", "separate")),
    "P0104": ("r27", "offline-base-setpoint", ("admitted", "offered", "separate")),
    "P0059": (
        "r26",
        "normalized-policy-at-time-zero",
        ("admitted", "clockMeasurable", "offered", "separate"),
    ),
    "P0215": ("r27", "schedule-and-loading-time", ("admitted", "offered", "ranking", "separate")),
    "P0455": ("r26", "price-on-null-event", ("admitted", "offered", "separate")),
    "P0047": ("r27", "disconnected-passenger-cycle", ("admitted", "deliveredPlan", "separate")),
    "P0473": ("r27", "supplier-optimum", ("admitted", "optimal", "separate")),
    "P0165": ("r26", "investment-boundary", ("admitted", "offered", "separate")),
}


def source(pid):
    _, _, checks = CASES[pid]
    stem = "Trial" + pid
    text = (ROOT / (pid + ".lean")).read_text(encoding="utf8")
    if "-- UNFOLD_PRIVATE" in text:
        from whole.open_helpers import TACTIC

        text = text.replace("-- UNFOLD_PRIVATE", TACTIC)
    text += f"""
theorem liveSeparation : ¬ (∀ p : _root_.WholeReference.Parameter,
  _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) :=
  fun h => {stem}.separate (h {stem}.par)
"""
    names = [stem + "." + n for n in checks] + ["liveSeparation"]
    return text + "".join("#print axioms " + n + "\n" for n in names), names


def check_ready(pid, work, compiler, *, projection=None):
    if pid not in CASES or proof_limits.expired():
        return None
    try:
        with proof_limits.attempt_window(95):
            proof_limits.mark_phase("current-separation-" + pid)
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            text, names = source(pid)
            if projection:
                text += projection
                names.append("Trial" + pid + ".observableGap")
            extra = None
            if projection and pid in ("P0047", "P0081"):
                from . import native39
                try:
                    expanded, extended = native39.no_replacement(pid, text, names)
                    extra = basis.rows.run_lean(compiler, work, ["--stdin"], expanded)
                    basis.rows.audit(extra, extended)
                    text, names = expanded, extended
                except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
                    # Another submission may still admit the original graph test.
                    extra = None
            if extra is None:
                out = basis.rows.run_lean(compiler, work, ["--stdin"], text)
                basis.rows.audit(out, names)
            else:
                out = extra
            if proof_limits.expired():
                return None
            source_hash = sha256((work / "Submission.lean").read_bytes()).hexdigest()
            ref_hash = sha256((work / "WholeReference.lean").read_bytes()).hexdigest()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
        return None
    origin, route, _ = CASES[pid]
    evidence = dict(
        status="different",
        scope="current-reference-graph",
        criterion="¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p))",
        route=route,
        inspiration=origin,
        theorems=names,
        compiled_submission_sha256=source_hash,
        reference_sha256=ref_hash,
        source_sha256=sha256(text.encode()).hexdigest(),
        audit_sha256=sha256(out.encode()).hexdigest(),
    )
    from . import native39
    native39.attach(pid, evidence, text, out, names, work)
    business = "counterexample-needs-review"
    if projection:
        from . import observables31
        side, metric, *_ = observables31.TESTS[pid]
        evidence["observable"] = metric
        evidence["attainable_by"] = side
        if pid in {"P0059", "P0455"}:
            evidence["limitation"] = "Pointwise only. The witness is outside the support of the process."
        else:
            business = "separated-observable"
    if evidence.get("semantic39", {}).get("kind") == "feasibility":
        business = "separated-feasibility"
    return dict(
        problem=pid,
        stage="lean",
        whole="different",
        strict_result="not-passed",
        criterion="lean-plan-1",
        scope="reference-only",
        proof_route="live-separation",
        business_status=business,
        certificate="refutation-of-whole-equivalence",
        strict_check=evidence,
        effective_check={"fixed": evidence},
    )
