"""Counterexample search on the replacement decision with fresh continuation rates.

Keep only input and plan constructors. The old objective and all historical
theorems are deliberately excluded. A successful search must establish a
strict bound against every rival plan and refute the live joint graph.
"""
from hashlib import sha256
import subprocess

import proof_limits
from whole import basis
from . import templates


def probe(rate, side, plan):
    text = templates.source(templates.index()["P0502"][0]["modules"]["Proof"]).decode("utf8")
    constructors, sep, _ = text.partition("theorem accepted :")
    if not sep or "theorem " in constructors:
        raise ValueError("Expected the bus input and decision constructors only")
    if rate not in (5, 0, 11) or side not in ("reference", "submission") or plan not in ("replace", "idle"):
        raise ValueError("Unknown bus trial")
    constructors = constructors.replace("=> 5 * n 0", f"=> {rate} * n 0")
    a, b = "submitted par", "WholeReference.model par"
    eliminate = "rcases hx.2.1 0 0 with h | h"
    if side == "reference":
        a, b = b, a
        eliminate = "rcases (hx.1.1 0).2.2.2.2 0 with h | h"
    direction = "mpr" if side == "submission" else "mp"
    return constructors + f"""
theorem separates :
    (WholeReference.model par).accepts d ∧
    ({a}).sense = .min ∧ ({b}).sense = .min ∧
    ({a}).feasible d {plan} ∧
    (∀ x, ({b}).feasible d x → ({a}).value d {plan} < ({b}).value d x) := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · norm_num [WholeReference.model, par, d]
  · simp only [WholeReference.model, submitted]
    norm_num [replace, idle, d, par, Fin.sum_univ_one]
  · intro x hx
    {eliminate}
    all_goals
      simp only [WholeReference.model, submitted]
      norm_num [replace, idle, d, par, Fin.sum_univ_one, h]

theorem refutation :
    ¬ ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro e
  obtain ⟨hd, _, _, hw, strict⟩ := separates
  obtain ⟨x,hx,_,v⟩ := ((e par).2 d hd _ _).{direction} ⟨_,hw,rfl,rfl⟩
  exact (ne_of_lt (strict _ hx)) v.symm
end BusLoad
end
#print axioms BusLoad.separates
#print axioms BusLoad.refutation
"""


def check_ready(pid, work, compiler, interface):
    if (pid != "P0502" or interface[0] != "WholeReference" or list(interface[-1]) != ["fixed"]
            or proof_limits.expired()):
        return
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    with proof_limits.attempt_window(150):
        for rate in (5, 0, 11):
            for side, plan in (("submission", "replace"), ("reference", "idle"), ("submission", "idle")):
                if proof_limits.expired():
                    return
                try:
                    proof_limits.mark_phase("replacement-counterexample")
                    text = probe(rate, side, plan)
                    names = ["BusLoad.separates", "BusLoad.refutation"]
                    log = basis.rows.run_lean(compiler, work, ["--stdin"], text)
                    basis.rows.audit(log, names)
                except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
                    continue
                if proof_limits.expired():
                    return
                check = dict(status="different", theorems=names, route="replacement-counterexample",
                             witness=dict(continuation_rate=rate, attainable_by=side, action=plan),
                             source_sha256=sha256(text.encode()).hexdigest(),
                             audit_sha256=sha256(log.encode()).hexdigest(),
                             compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                             reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest())
                return dict(problem=pid, stage="lean", whole="different", scope="reference-only",
                            proof_route=check["route"], certificate="refutation-of-whole-equivalence",
                            business_status="separated-cost", strict_check=check,
                            effective_check={"fixed": check})
