import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P0079. Active-processing deterministic equivalent in mathematical_model.tex,
lines 5 and 13–80. The common assignment and all scenario start decisions are
observable. M3 and M11 do not equate the machine evaluation with actual completion.
Scenario weights are supplied coefficients; the source adds no normalization row. -/
namespace WholeReference
open scoped BigOperators
noncomputable section

structure Parameter where
  machines : Nat
  jobs : Nat
  scenarios : Nat

structure Input (p : Parameter) where
  times : Finset Int
  processing : Fin p.machines → Fin p.jobs → Fin p.scenarios → ℝ
  release : Fin p.jobs → ℝ
  demand : Fin p.machines → Fin p.jobs → ℝ
  capacity : Fin p.machines → ℝ
  weight : Fin p.scenarios → ℝ

structure Plan (p : Parameter) where
  assigned : Fin p.machines → Fin p.jobs → Bool
  starts : Fin p.machines → Fin p.jobs → Int → Fin p.scenarios → Bool

structure Decision (p : Parameter) where
  plan : Plan p
  finish : Fin p.scenarios → ℝ
  machineFinish : Fin p.machines → Fin p.scenarios → ℝ

abbrev Value (_p : Parameter) := ℝ

def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ j, (∑ i, if x.plan.assigned i j then 1 else 0 : Nat) = 1) ∧
  (∀ i w, x.machineFinish i w ≤ x.finish w) ∧
  (∀ i j w, (∑ t ∈ d.times,
    if x.plan.starts i j t w then (t : ℝ) + d.processing i j w else 0) ≤ x.finish w) ∧
  (∀ i j t, t ∈ d.times → ∀ w, x.plan.starts i j t w = true → x.plan.assigned i j = true) ∧
  (∀ j w, (∑ i, ∑ t ∈ d.times, if x.plan.starts i j t w then 1 else 0 : Nat) = 1) ∧
  (∀ i t, t ∈ d.times → ∀ w, (∑ j, ∑ u ∈ d.times,
    if x.plan.starts i j u w = true ∧ u ≤ t ∧ (t : ℝ) < (u : ℝ) + d.processing i j w
    then d.demand i j else 0) ≤ d.capacity i) ∧
  (∀ i j t, t ∈ d.times → (t : ℝ) < d.release j → ∀ w, x.plan.starts i j t w = false) ∧
  (∀ w, 0 ≤ x.finish w) ∧ (∀ i w, 0 ≤ x.machineFinish i w)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => ∀ i j w, 0 < d.processing i j w
  feasible := feasible
  -- The source has no start coordinates outside T. Their values must be hidden.
  observe := fun d x => ⟨x.plan.assigned, fun i j t w => decide (t ∈ d.times) && x.plan.starts i j t w⟩
  value := fun d x => ∑ w, d.weight w * x.finish w
  sense := .min

end
end WholeReference
