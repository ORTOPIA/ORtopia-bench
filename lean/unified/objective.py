"""Proofs for a declared objective variable, with scores and decisions checked together."""

from hashlib import sha256
import re
import subprocess

import proof_limits
from whole import basis, effective_search, graph_arithmetic, general_kernel as kernel


def _transfer(encode, decode):
    return f"""  intro p
  constructor
  · intro d hd x hx
    refine ⟨{encode}, ?_, ?_, ?_⟩
    all_goals
      first
      | exact ⟨hx, le_rfl⟩
      | exact ⟨le_rfl, hx⟩
      | exact ⟨rfl, hx⟩
      | exact ⟨hx, rfl⟩
      | rfl
      | exact le_rfl
      | assumption
      | (constructor <;> first | exact le_rfl | rfl | ortopia_from hx)
  · intro d hd x hx
    refine ⟨{decode}, ?_, ?_, ?_⟩
    all_goals
      first
      | exact hx.1
      | exact hx.2
      | rfl
      | exact neg_le_neg hx.1
      | exact neg_le_neg hx.2
      | exact le_rfl
      | ortopia_from hx
"""


def _score_bounds(compiler, work, text):
    with proof_limits.attempt_window(55):
        log = basis.rows.run_lean(compiler, work, ["--stdin"], text)
        basis.rows.audit(log, ["scoreTransfers", "Effective.recover", "Effective.thresholds"])
    return log


def _prefix():
    return (
        "".join("import " + n + "\n" for n in graph_arithmetic.IMPORTS)
        + """import Submission
import PlanGraph
import GraphTransfer
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
"""
        + kernel.OPTIONS
        + effective_search.GOLD
        + "WholeReference.model p\n"
    )


def candidate(compiled):
    if compiled["raw_type"] == "((GPlan p) × (GValue p))" and compiled["value"] == "(Prod.snd x)":
        return "(x,(gold p).value d x)", "x.1"
    if compiled["raw_type"] == "((GValue p) × (GPlan p))" and compiled["value"] == "(Prod.fst x)":
        return "((gold p).value d x,x)", "x.2"
    return None


def score_source(compiled):
    return (
        _prefix()
        + (effective_search.HERE / "Transfers.lean").read_text(encoding="utf8")
        + "\ntheorem scoreTransfers : ∀ p, Effective.Equivalent (gold p) (submitted p) := by\n"
        + _transfer(*candidate(compiled))
        + "\nend\n#print axioms scoreTransfers\n#print axioms Effective.recover\n#print axioms Effective.thresholds\n"
    )


def _evidence(work, text, log):
    return dict(
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        source_sha256=sha256(text.encode()).hexdigest(),
        log_sha256=sha256(log.encode()).hexdigest(),
    )


def check(pid, work, compiler, compiled):
    if not candidate(compiled) or proof_limits.expired():
        return None
    try:
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
    except (OSError, ValueError, RuntimeError):
        return None
    observation = {}
    # An explicit restricted point can refute an exact graph, even when
    # tightening the extra variable preserves every optimal decision.
    if pid == "P0450":
        try:
            text = _prefix() + (effective_search.HERE / "Lift450.lean").read_text(encoding="utf8")
            proof_limits.mark_phase("declared-objective-probe")
            with proof_limits.attempt_window(60):
                log = basis.rows.run_lean(compiler, work, ["--stdin"], text)
                basis.rows.audit(
                    log, ["Lift450.admitted", "Lift450.feasible", "scoreDifference", "scoreGap"]
                )
            states = re.findall(r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", log)
            if len(states) == 2 and states[0] == "different":
                observation = dict(
                    _evidence(work, text, log), status="different", theorems=["scoreDifference"]
                )
                if states[1] == "equivalent":
                    from . import native39
                    fixed = dict(_evidence(work, text, log), status="separated-cost", theorems=["scoreGap"])
                    native39.attach(pid, fixed, text, log,
                                    ["Lift450.admitted", "Lift450.feasible", "scoreDifference", "scoreGap"], work)
                    return dict(
                        problem=pid,
                        stage="lean",
                        whole="different",
                        business_status="separated-cost",
                        certificate="refutation-of-whole-equivalence",
                        strict_check=observation,
                        proof_route="declared-objective",
                        effective_check={"fixed": fixed},
                    )
        except (ValueError, OSError, subprocess.TimeoutExpired):
            pass
    proof_limits.mark_phase("declared-objective-transfers")
    try:
        text = score_source(compiled)
        log = _score_bounds(compiler, work, text)
    except (ValueError, OSError, subprocess.TimeoutExpired):
        return {"graph_refutation": observation} if observation else None
    proof = dict(
        _evidence(work, text, log),
        status="equivalent",
        criterion="Effective.Equivalent",
        method="two-way-no-worse",
        theorems=["scoreTransfers", "Effective.recover", "Effective.thresholds"],
    )
    result = dict(
        problem=pid,
        stage="lean",
        whole="different" if observation else "unknown",
        business_status="equivalent",
        proof_route="declared-objective",
        effective_check={"fixed": proof},
        certificate="effective-thresholds",
    )
    if observation:
        result["strict_check"] = observation
    return result
