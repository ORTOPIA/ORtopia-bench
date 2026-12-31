"""Probe observed values on coordinates excluded by a submitted guard.

A terminal vertex and a state with negative inventory are different
instances of this problem. Neither witness depends on the objective: Lean
must exclude every reference lift of the same observed plan.
"""
import re

from whole import solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS
_FIXED = re.compile(r"\b(x\.(\w+))\s+\((\w+)\s+\w+\)\s*=\s*0\b")


def _record(items):
    return "⟨" + ", ".join(items) + "⟩"


def _constant(f, value):
    return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + value


def _terminal(reference):
    if not re.search(r"abbrev Parameter := (Nat|ℕ)\b", reference):
        return None
    inputs = solver_inputs._fields(reference, "Input", "d")
    fields = solver_inputs._fields(reference, "Plan", "x")
    if not inputs or not fields or not any(f.result == "Bool" and len(f.args) == 2 for f in fields):
        return None
    positive = set(re.findall(r"(?:0\s*<|1\s*≤)\s*(d\.\w+)", solver_inputs._admission(reference)))
    for full, column, endpoint in _FIXED.findall(reference):
        if not any(f.name == full and len(f.args) == 1 and f.result in solver_inputs._REAL for f in fields):
            continue
        if "WholeReference." + endpoint not in solver_transfer.helpers(reference):
            continue
        active = positive | {full}
        values = []
        for f in inputs + fields:
            if f.result == "Bool":
                value = "false"
            elif f.result in solver_inputs._REAL + solver_inputs._NAT:
                value = "1" if f.name in active else "0"
            else:
                return None
            values.append(_constant(f, value))
        definitions = ", ".join(solver_transfer.helpers(reference))
        proof = _TERMINAL.replace("@end@", endpoint).replace("@field@", column)
        return dict(param="0", data=_record(values[:len(inputs)]), plan=_record(values[len(inputs):]),
                    admit=f"    norm_num [gold, WholeReference.model, {definitions}, p, d]",
                    proof=proof, preamble="")
    return None


def profile(reference, compiled):
    if compiled.get("observe") != "x":
        return None
    rows = compiled.get("feasible", "")
    if "Finset.card" in rows and _terminal(reference):
        return "terminal-coordinate"
    if (all(key in rows for key in ("IsProbabilityMeasure", "MeasurableSet", "Subtype.val"))
            and "ℝ≥0∞" in reference and re.search(r"\.lead\s*=\s*1\b", reference)
            and re.search(r"\{\w+\}\s*=\s*1\s*/\s*2\b", reference)):
        return "state-guard"
    return None


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


def trial(reference, compiled, index=0):
    name = profile(reference, compiled)
    if name is None or type(index) is not int or index < 0:
        raise ValueError("invalid guarded path trial")
    if name == "terminal-coordinate":
        proposal = _terminal(reference)
    else:
        proposal = dict(param="⟨2,1⟩", data="⟨1,1,twoPoints,(0,fun _ => 0)⟩",
                        plan="⟨fun _ s => if 0 ≤ s.1 then Measure.dirac 0 else 0⟩",
                        preamble=_PROBABILITY, admit=_ADMIT, proof=_STATE)
    body = _TRIAL.replace("@index@", str(index))
    for key, value in proposal.items():
        body = body.replace("@" + key + "@", value)
    return body


_TERMINAL = """    · have emptyCard (s : Finset (Fin 0)) : s.card = 0 := by
        have h : s = ∅ := by
          ext i
          exact Fin.elim0 i
        rw [h, Finset.card_empty]
      dsimp only [x,d,p,submitted]
      try simp only [emptyCard]
      norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.forall_fin_succ]
      all_goals exact ⟨0, by norm_num⟩
    · rintro ⟨y,hy,hp,hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [gold, WholeReference.model, WholeReference.feasible] at hy
      have fixed : WholeReference.Plan.@field@ x (WholeReference.@end@ p) = 0 := by ortopia_from hy
      norm_num [x] at fixed"""

_PROBABILITY = """open MeasureTheory
open scoped ENNReal

private def twoPoints : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private theorem pointMass (a : ℝ) :
    twoPoints {a} = if a = 0 ∨ a = 1 then (1 / 2 : ℝ≥0∞) else 0 := by
  by_cases h : a = 0
  · subst a
    simp [twoPoints, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]
  by_cases g : a = 1
  · subst a
    simp [twoPoints, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]
  simp [twoPoints, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator, h, g, Ne.symm h, Ne.symm g]

private theorem thirdMoment (a : ℝ) :
    Integrable (fun z : ℝ => z^3) ((1/2 : ℝ≥0∞) • Measure.dirac a) := by
  have h : Integrable (fun z : ℝ => z^3) (Measure.dirac a) := by
    apply (integrable_const (a^3)).congr
    simp [Filter.EventuallyEq, ae_dirac_eq]
  exact h.smul_measure (by simp)
"""

_ADMIT = """    refine ⟨⟨by decide, by decide, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_, trivial⟩,
      rfl, 1, zero_lt_one, ?_, ?_⟩
    · constructor
      change twoPoints Set.univ = 1
      simp [twoPoints, Measure.add_apply, Measure.smul_apply]
      simpa only [one_div] using ENNReal.add_halves 1
    · rw [ae_iff]
      simp [d, twoPoints, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator]
    · exact (thirdMoment 0).add_measure (thirdMoment 1)
    · intro z
      change twoPoints {z} ≠ 1
      rw [pointMass]
      split
      · intro h
        have hh := ENNReal.add_halves 1
        rw [h] at hh
        have bad := congrArg ENNReal.toReal hh
        norm_num [ENNReal.toReal_add] at bad
      · exact zero_ne_one
    · simpa only [if_pos (Or.inl rfl : (0 : ℝ) = 0 ∨ 0 = 1)] using pointMass 0
    · change twoPoints {1} = 1 / 2
      rw [pointMass, if_pos (Or.inr rfl)]"""

_STATE = """    · dsimp only [submitted, x]
      constructor
      · intro t s hs
        simp only [if_pos hs.1]
        exact ⟨inferInstance, by simp [Measure.dirac_apply, Set.indicator]⟩
      · intro t A hA
        convert (measurable_const (a := (Measure.dirac (0 : ℝ)) A)) using 1
        funext s
        simp only [if_pos s.property.1]
    · rintro ⟨y,hy,hp,hv⟩
      change y = x at hp
      subst y
      have required := ((hy 0).2 (-1, fun _ => 0)).1
      have bad : (if (0 : ℝ) ≤ -1 then Measure.dirac (0 : ℝ) else 0) Set.univ = 1 :=
        required.measure_univ
      norm_num at bad"""

_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial@index@
@preamble@
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 => exact some ⟨(@param@ : GParam), @data@⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 550000 =>
    let p : GParam := @param@
    let d : GInput p := @data@
    refine some ⟨p, d, ?_⟩
@admit@
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := @param@
    let d : GInput p := @data@
    let x : (submitted p).Raw d := @plan@
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x
      (admitted.get (by rfl)).2.property ?_ ?_ (h p)
@proof@
  | exact .unknown
end Trial@index@
#print axioms Trial@index@.finding
#print axioms Trial@index@.admitted
#reduce Trial@index@.finding.status
#reduce Trial@index@.sampleInput.isSome
#reduce Trial@index@.admitted.isSome
"""
