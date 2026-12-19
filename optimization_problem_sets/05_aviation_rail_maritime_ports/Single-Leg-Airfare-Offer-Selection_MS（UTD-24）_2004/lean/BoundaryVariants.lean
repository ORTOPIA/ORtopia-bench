import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Ineq

namespace BoundaryVariants
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  products : Nat
  periods : Nat
  seats : Nat

abbrev Fare (p : Parameter) := Fin p.products
abbrev Offer (p : Parameter) := Finset (Fare p)
structure Input (p : Parameter) where
  fare : Fare p → ℝ
  chance : Offer p → Fare p → ℝ
  noPurchase : Offer p → ℝ
  arrival : ℝ

def probability {p : Parameter} (d : Input p) (s : Offer p) : ℝ := ∑ j in s, d.chance s j
def income {p : Parameter} (d : Input p) (s : Offer p) : ℝ := ∑ j in s, d.chance s j*d.fare j

def nondominated {p : Parameter} (d : Input p) (s : Offer p) : Prop :=
  ¬ ∃ a : Offer p → ℝ, (∀ u, 0 ≤ a u) ∧ (∑ u, a u) = 1 ∧
      let q := ∑ u, a u * probability d u
      let r := ∑ u, a u * income d u
      ((q ≤ probability d s ∧ income d s < r) ∨ (q < probability d s ∧ income d s ≤ r))

abbrev Plan (p : Parameter) := Fin p.periods → Fin p.seats → Offer p
structure Raw (p : Parameter) where
  chosen : Plan p
  revenue : Fin (p.periods+1) → Fin (p.seats+1) → ℝ

def offerValue {p : Parameter} (d : Input p) (before oneLess : ℝ) (s : Offer p) : ℝ :=
  d.arrival*(income d s - probability d s*(before-oneLess)) + before

def accepts {p : Parameter} (d : Input p) : Prop :=
  (∀ j, 0 ≤ d.fare j) ∧ (∀ j k, j ≤ k → d.fare k ≤ d.fare j) ∧
  0 ≤ d.arrival ∧ d.arrival ≤ 1 ∧
  (∀ s j, 0 ≤ d.chance s j ∧ (j ∉ s → d.chance s j = 0)) ∧
  (∀ s, 0 ≤ d.noPurchase s ∧ probability d s + d.noPurchase s = 1)

-- Finite sets themselves identify actions. Indexing them in nondescending
-- purchase probability only renames those actions (ties are unrestricted).
def model (corner : ℝ) (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Raw p
  accepts := accepts
  feasible := fun d x =>
    x.revenue 0 0 = corner ∧ (∀ t : Fin p.periods, x.revenue t.succ 0 = 0) ∧
    (∀ k : Fin p.seats, x.revenue 0 k.succ = 0) ∧
    ∀ t k, let value := offerValue d (x.revenue t.castSucc k.succ) (x.revenue t.castSucc k.castSucc)
           nondominated d (x.chosen t k) ∧ x.revenue t.succ k.succ = value (x.chosen t k) ∧
           ∀ s, nondominated d s → value s ≤ x.revenue t.succ k.succ
  observe := fun _ x => x.chosen
  value := fun _ x => x.revenue (Fin.last p.periods) (Fin.last p.seats)
  sense := .max

-- For a sure sale at fare one in the last period/seat, the corner affects the
-- offer's value even though both printed edge conditions hold at positive indices.
theorem corner_changes_first_revenue :
    (1 : ℝ) * (1 - 1*(0-0)) + 0 ≠ 1 * (1 - 1*(0-1)) + 0 := by norm_num

end
end BoundaryVariants
