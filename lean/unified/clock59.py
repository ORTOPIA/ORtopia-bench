"""Check the submitted dispatch recursion against its own public observations.

This experiment applies only when Lean can identify the recursion with the
live objective, prove the policy admissible and derive a positive-mass history
from the live reference law. If any check fails, keep searching.
"""
from hashlib import sha256
from pathlib import Path
import subprocess

import proof_limits
from whole import basis

_NAMES = (
    "admitted", "offered", "formula", "scoreZero", "actualRequest", "lawJoint",
    "jointPolicy", "separates", "observableGap", "liveSeparation",
    "inverseClock", "causalClock", "secondKernel",
)


def source():
    return (Path(__file__).with_suffix(".lean").read_text(encoding="utf8") + "\n"
            + (Path(__file__).with_name("native39") / "P0059.lean").read_text(encoding="utf8"))


def check_ready(pid, work, compiler, interface):
    if (pid != "P0059" or interface[0] != "WholeReference"
            or list(interface[-1]) != ["fixed"] or proof_limits.expired()):
        return None
    try:
        with proof_limits.attempt_window(180):
            proof_limits.mark_phase("positive-time-dispatch")
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            text = source()
            names = ["Clock59." + name for name in _NAMES]
            out = basis.rows.run_lean(compiler, work, ["--stdin"], text)
            basis.rows.audit(out, names)
            if proof_limits.expired():
                return None
            sub = sha256((work / "Submission.lean").read_bytes()).hexdigest()
            ref = sha256((work / "WholeReference.lean").read_bytes()).hexdigest()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
        return None

    evidence = dict(
        status="different",
        scope="current-reference-graph",
        criterion="¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p))",
        route="positive-time-dispatch",
        observable="second-arrival-pairing-probability",
        positive_event=(
            "One type, arrival rate 2, departure rate 1. The first two events "
            "are arrivals with waits s > 2 and 1/2 < t ≤ 1. This event has "
            "positive probability under every feasible reference law."
        ),
        finding=(
            "The submitted public policy pairs with probability 1 on this event. "
            "Every feasible reference process implementing that observation pairs "
            "there with positive probability. The submitted recursion queries the "
            "same policy at s+t instead of t, producing pairing probability 0."
        ),
        limitation=(
            "The graph test separately uses normalization at time zero. "
            "The positive-time dispatch discrepancy is independent of that test. "
            "No claim is made about a difference in long-run optimal values."
        ),
        theorems=names,
        compiled_submission_sha256=sub,
        reference_sha256=ref,
        source_sha256=sha256(text.encode()).hexdigest(),
        audit_sha256=sha256(out.encode()).hexdigest(),
    )
    from . import native39
    native39.attach(pid, evidence, text, out, names, work)
    return dict(
        problem=pid, stage="lean", whole="different", strict_result="not-passed",
        criterion="lean-plan-1", scope="reference-only", proof_route="live-separation",
        business_status="separated-observable",
        certificate="refutation-of-whole-equivalence",
        strict_check=evidence, effective_check={"fixed": evidence},
    )
