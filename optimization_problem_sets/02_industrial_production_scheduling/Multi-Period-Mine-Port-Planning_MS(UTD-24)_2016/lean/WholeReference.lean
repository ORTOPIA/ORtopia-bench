import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  mines : Nat
  ports : Nat
  sizes : Nat
  attributes : Nat
  periods : Nat
  schedules : Fin mines → Nat
  products : Fin ports → Fin sizes → Nat

abbrev Quality (p : Parameter) := (b : Fin p.ports) → (l : Fin p.sizes) →
  Fin (p.products b l) → Fin p.attributes → Fin p.periods → ℝ

structure Input (p : Parameter) where
  earliest : Fin p.periods → Fin p.periods
  latest : Fin p.periods → Fin p.periods
  qualityWeight : ℝ
  scheduleWeight : ℝ
  conversion : ℝ
  scheduleValue : (m : Fin p.mines) → Fin (p.schedules m) → ℝ
  capacity : Fin p.ports → Fin p.periods → ℝ
  upper : Quality p
  lower : Quality p
  penalty : Fin p.attributes → ℝ
  production : (m : Fin p.mines) → Fin (p.schedules m) → Fin p.sizes → Fin p.periods → ℝ
  composition : (m : Fin p.mines) → Fin (p.schedules m) → Fin p.sizes → Fin p.attributes → Fin p.periods → ℝ

structure Plan (p : Parameter) where
  select : (m : Fin p.mines) → Fin (p.schedules m) → Bool
  route : (b : Fin p.ports) → (l : Fin p.sizes) → Fin (p.products b l) →
    (m : Fin p.mines) → Fin (p.schedules m) → Fin p.periods → Fin p.periods → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  ∀ t, d.earliest t ≤ t ∧ t ≤ d.latest t

def arrivals {p : Parameter} (d : Input p) (x : Plan p) (b : Fin p.ports)
    (l : Fin p.sizes) (n : Fin (p.products b l)) (t : Fin p.periods)
    (weight : (m : Fin p.mines) → Fin (p.schedules m) → Fin p.periods → ℝ) : ℝ :=
  ∑ m, ∑ j, ∑ u, if d.earliest t ≤ u ∧ u ≤ t then
    x.route b l n m j t u * weight m j u else 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ m, (∑ j, bit (x.select m j)) = 1) ∧
  (∀ b t, (∑ l, ∑ n, d.conversion * arrivals d x b l n t (fun _ _ _ => 1)) ≤ d.capacity b t) ∧
  (∀ m j l u, (∑ b, ∑ n, ∑ t, if u ≤ t ∧ t ≤ d.latest u then
    d.conversion * x.route b l n m j t u else 0) = bit (x.select m j) * d.production m j l u) ∧
  (∀ b l n m j t u, 0 ≤ x.route b l n m j t u ∧
    (¬ (u ≤ t ∧ (d.earliest t ≤ u ∨ t ≤ d.latest u)) → x.route b l n m j t u = 0))

def penaltyCost {p : Parameter} (d : Input p) (x : Plan p) (b : Fin p.ports)
    (l : Fin p.sizes) (n : Fin (p.products b l)) (q : Fin p.attributes) (t : Fin p.periods) : ℝ :=
  let mass := arrivals d x b l n t (fun _ _ _ => 1)
  let quantity := arrivals d x b l n t (fun m j u => d.composition m j l q u)
  d.conversion * d.penalty q * (max 0 (quantity - d.upper b l n q t * mass) +
    max 0 (d.lower b l n q t * mass - quantity))

def objective {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  ∑ t, (d.qualityWeight * (∑ b, ∑ l, ∑ n, ∑ q, penaltyCost d x b l n q t) -
    d.scheduleWeight * ∑ m, ∑ j, bit (x.select m j) * d.scheduleValue m j)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := objective
  sense := .min

end
end WholeReference
