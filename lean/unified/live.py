"""Fresh model proofs for all public contracts. No proof file or previous answer is an input."""

from __future__ import annotations

from hashlib import sha256
import re
from pathlib import Path
import subprocess

import proof_limits
from whole import basis, general_kernel as kernel


def digest(data):
    return sha256(data).hexdigest()


def imports(module, has_mathlib):
    names = ["PlanGraph", "GraphTransfer", "Pilot"]
    if module == "Reference":
        names.append("Probe")
    return "".join("import " + name + "\n" for name in names) + (
        "set_option linter.unnecessarySeqFocus false\nset_option linter.unreachableTactic false\n"
        if has_mathlib
        else ""
    )


def _direction(pid, module, gold, submission):
    point = "exact Probe.p" if module == "Reference" else kernel._point(pid, 2)
    body = f"""  | ortopia_try 60000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, ({gold} q).sense ≠ ({submission} q).sense)
      (p : GParam) => bad p ((h p).1)) ?_ ?_
    · intro q clash
      solve | cases clash
    · {point}
"""
    if pid == "P0448":
        for side in ("true", "false"):
            body += f"""  | ortopia_try 60000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := ⟨0, 0, 0, fun _ => 0, {side}⟩
    have clash := (h p).1
    solve | cases clash
"""
    return body


def _maps(gold, submission):
    # Transport the decision, its declared score, or both, through product
    # coordinates. The proof never presumes that the declared score is correct.
    f = f"({gold} p).value d x"
    o = f"({gold} p).observe d x"
    a = f"({submission} p).observe d x"
    forward = (
        "x",
        f"(x, {f})",
        f"({f}, x)",
        f"({o}, {f})",
        f"({f}, {o})",
        f"(x, ({f}, ()))",
        f"(({f}, ()), x)",
        "(x, ())",
        "((), x)",
        "(x, x)",
        "x.1",
        "x.2",
        o,
    )
    backward = ("x", "x.1", "x.2", a, "x.1.1", "x.2.1", "x.1.2", "x.2.2")
    return forward, backward


def _transfer(expressions):
    close = (
        "first | rfl | assumption | exact hx.1 | exact hx.2 | exact hx.1.symm | exact hx.2.symm "
        "| exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | exact ⟨hx, trivial⟩ | exact ⟨trivial, hx⟩ "
        "| exact ⟨hx, hx⟩ | ortopia_from hx | (have both := And.intro hd hx; ortopia_from both)"
    )
    return "      first\n" + "".join(
        f"      | ortopia_try 24000 => (refine ⟨{expr}, ?_, ?_, ?_⟩ <;> ({close}))\n"
        for expr in expressions
    )


def branch(pid, module, rule, ref, candidate="submitted", suffix="Live"):
    # ref is a private expression from kernel._prepare, candidate is always
    # a checker-generated constant. Neither can be supplied by input JSON.
    g = "gold" + suffix
    name = "compare" + suffix
    forward, backward = _maps(g, candidate)
    return (
        f"""def {g} (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {ref}
def {name} : Pilot.Finding (∀ p, PlanGraph.Equivalent ({g} p) ({candidate} p)) := by
  first
"""
        + _direction(pid, module, g, candidate)
        + f"""  | ortopia_try 60000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd y v
    exact Iff.rfl
  | ortopia_try 350000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
{_transfer(forward)}    · intro d hd x hx
{_transfer(backward)}  | exact .unknown
#print axioms {name}
#reduce {name}.status
"""
    )


def check_ready(pid, work, compiler, interface):
    """Both graph directions or a typed refutation for every reference variant."""
    if proof_limits.expired():
        return None
    module, *_, rules = interface
    header = (
        "import Submission\n"
        + imports(module, isinstance(compiler, basis.rows.LeanWithImports))
        + kernel.OPTIONS
    )
    names = ["compareLive" + str(i) for i in range(len(rules))]
    text = (
        header
        + "".join(
            branch(pid, module, k, v, suffix="Live" + str(i))
            for i, (k, v) in enumerate(rules.items())
        )
        + "end\n"
    )
    proof_limits.mark_phase("current-model-transfer")
    try:
        with proof_limits.attempt_window(65):
            out = basis.rows.run_lean(compiler, work, ["--stdin"], text)
            basis.rows.audit(out, names)
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
        return None
    verdicts = read_states(out)
    if len(verdicts) != len(names) or proof_limits.expired():
        return None
    proof = dict(
        route="current-model-transfer",
        theorems=names,
        scope="reference-only",
        criterion="PlanGraph.Equivalent",
        source_sha256=digest(text.encode()),
        compiled_submission_sha256=digest((work / "Submission.lean").read_bytes()),
        reference_sha256=digest((work / (module + ".lean")).read_bytes()),
        log_sha256=digest(out.encode()),
        rules=dict(zip(rules, verdicts)),
    )
    if len(set(verdicts)) != 1 or verdicts[0] == "unknown":
        return None
    positive = verdicts[0] == "equivalent"
    proof["status"] = verdicts[0]
    result = dict(
        problem=pid,
        stage="lean",
        whole=verdicts[0],
        proof_route=proof["route"],
        business_status="equivalent" if positive else "counterexample-needs-review",
        effective_check={"fixed": proof},
        certificate=(
            "universal-whole-equivalence" if positive else "refutation-of-whole-equivalence"
        ),
    )
    if len(rules) > 1:
        result["variants"] = proof["rules"]
    return result


def read_states(output):
    return re.findall(r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", output)


def model_header(interface):
    module, param, inp, plan, val, _ = interface
    return (
        f"abbrev GParam := {param}\nabbrev GInput := {inp}\n"
        f"abbrev GPlan := {plan}\nabbrev GValue (p : GParam) := {val}\n"
    )


def refute_predicate_direction(profile, work, compiler, base):
    """A direction mismatch has no division or square-root preconditions.

    Try this only for type-checked legacy predicates blocked on a separate
    arithmetic-domain obligation. Failure leaves that obligation unresolved.
    """
    if not profile.witnesses or proof_limits.expired():
        return False
    point = profile.witnesses[0][0]
    text = f"""import Predicates
import PlanGraph
open WholeReference
set_option autoImplicit false
theorem currentDirection :
    ¬ (∀ p, PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  have bad := (h ({point})).1
  cases bad
#print axioms currentDirection
"""
    try:
        with proof_limits.attempt_window(60):
            proof_limits.mark_phase("legacy-direction")
            basis.compile_module(compiler, work, Path(basis.LEAN) / "whole" / "PlanGraph.lean")
            log = basis.rows.run_lean(compiler, work, ["--stdin"], text)
            basis.rows.audit(log, ["currentDirection"])
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return False
    base.update(
        proof_route="current-direction",
        business_status="counterexample-needs-review",
        certificate="refutation-of-whole-equivalence",
        strict_check=dict(
            scope="strict-public-interface",
            theorems=["currentDirection"],
            source_sha256=digest(text.encode()),
            log_sha256=digest(log.encode()),
            compiled_submission_sha256=digest((work / "Predicates.lean").read_bytes()),
        ),
    )
    return True
