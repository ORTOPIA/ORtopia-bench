import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P0111. The finite batching-window model (5/12), (6), (7), (D).
Use the directly supplied calibrated utilities permitted by lines 15–26.
The optional behavioral feature calculation (1) is upstream of those inputs.
The plan is the displayed menu; random choices and tie-breaking are not decisions. -/
namespace WholeReference
open scoped BigOperators
noncomputable section

structure Parameter where
  drivers : Nat
  orders : Nat

structure Input (p : Parameter) where
  maxExposure : Nat
  maxMenu : Nat
  attractiveness : Fin p.drivers → Fin p.orders → ℝ
  decline : Fin p.drivers → ℝ

abbrev Plan (p : Parameter) := Fin p.drivers → Fin p.orders → Bool
abbrev Value (_p : Parameter) := ℝ

def displayedUtility {p : Parameter} (d : Input p) (x : Plan p) (i : Fin p.drivers)
    (j : Fin p.orders) : ℝ := if x i j then d.attractiveness i j else 0

def selectionProbability {p : Parameter} (d : Input p) (x : Plan p) (i : Fin p.drivers)
    (j : Fin p.orders) : ℝ :=
  displayedUtility d x i j / (d.decline i + ∑ k, displayedUtility d x i k)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.drivers ∧ 0 < p.orders ∧ 0 < d.maxMenu ∧ 0 < d.maxExposure ∧
    (∀ i, 0 < d.decline i) ∧ (∀ i j, 0 ≤ d.attractiveness i j)
  -- Bounds above the population size have the same effect as the finite maxima (L14).
  feasible := fun d x =>
    (∀ j, (∑ i, if x i j then 1 else 0 : Nat) ≤ min d.maxExposure p.drivers) ∧
    (∀ i, (∑ j, if x i j then 1 else 0 : Nat) ≤ min d.maxMenu p.orders)
  observe := fun _ x => x
  value := fun d x => ∑ j, (1 - ∏ i, (1 - selectionProbability d x i j))
  sense := .max

end
end WholeReference
