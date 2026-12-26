import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace TwoWaveKitchen
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  orders : Nat
  leaves : Nat
  horizon : Nat
abbrev I (p : Parameter) := Fin p.orders
abbrev W (p : Parameter) := Fin p.leaves
abbrev T (p : Parameter) := Fin (p.horizon+1)
abbrev Resource := Fin 2
structure Input (p : Parameter) where
  orders : W p → Finset (I p)
  probability : W p → ℝ
  release : I p → ℝ
  cook : I p → Resource -- one dedicated cook for each food
  fresh : Resource → ℝ
  outTime : I p → ℝ
  backTime : I p → ℝ
  between : I p → I p → ℝ
  capture : ℝ
  promise : ℝ
  capacity : Nat
structure Job (p : Parameter) where
  start : T p
  depart : T p
  vehicle : Resource
  deriving DecidableEq
abbrev Plan (p : Parameter) := W p → I p → Option (Job p)
structure Decision (p : Parameter) where
  job : W p → I p → Job p
  arrived : W p → I p → ℝ
  returned : W p → Resource → T p → ℝ
def used {p : Parameter} (x : Decision p) (w : W p) (i : I p) (v : Resource) (t : T p) :=
  (x.job w i).vehicle=v ∧ (x.job w i).depart=t
def firstObs {p : Parameter} (d : Input p) (w : W p) := (d.orders w).filter fun i => d.release i < 1
def starts {p : Parameter} (d : Input p) (x : Decision p) (w : W p) :=
  (d.orders w).filter fun i => (x.job w i).start.val=1
attribute [local instance] Classical.propDecidable
def feasible {p : Parameter} (d : Input p) (x : Decision p) (w : W p) :=
  (∀ i ∈ d.orders w, let j := x.job w i
    1 ≤ j.start.val ∧ d.release i < (j.start.val:ℝ) ∧ j.start.val+1 ≤ j.depart.val ∧ d.capture < (j.depart.val:ℝ) ∧
    d.capture ≤ x.arrived w i ∧ x.arrived w i ≤ p.horizon ∧
    x.arrived w i-(j.start.val+1:ℝ) ≤ d.fresh (d.cook i) ∧
    ∀ v t, let y : ℝ := if used x w i v t then 1 else 0
           (y-1)*p.horizon+x.arrived w i+d.backTime i ≤ x.returned w v t ∧
           (t.val:ℝ)*y+d.outTime i ≤ x.arrived w i ∧
           ∀ u : T p, d.capture ≤ (u.val:ℝ) → u.val<t.val → x.returned w v u ≤ y*t.val+p.horizon*(1-y)) ∧
  (∀ i ∈ d.orders w, ∀ j ∈ d.orders w, i ≠ j →
    (d.cook i=d.cook j → (x.job w i).start ≠ (x.job w j).start) ∧
    (-((p.horizon:Nat):ℝ)+d.between i j ≤ x.arrived w j-x.arrived w i)) ∧
  ∀ v t, let num := ((d.orders w).filter fun i => used x w i v t).card
         num ≤ d.capacity ∧ num ≤ 1 ∧ (d.capture ≤ (t.val:ℝ) → d.capture ≤ x.returned w v t ∧ x.returned w v t ≤ p.horizon)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  -- With two vehicles, (A10) quantified over every vehicle forces every
  -- adjacency indicator to zero. (A9) then implies a singleton departure.
  accepts := fun d => 1<d.capture ∧ d.capture<2 ∧ 0<d.capacity ∧ 2 ≤ p.horizon ∧
    (∑ w, d.probability w)=1 ∧ (∀ w, 0<d.probability w) ∧
    (∀ i, 0 ≤ d.release i ∧ d.release i<d.capture ∧ d.release i ≠ 1 ∧
      0<d.outTime i ∧ 0<d.backTime i ∧ 0 ≤ d.fresh (d.cook i)-d.outTime i ∧ d.fresh (d.cook i)-d.outTime i<1) ∧
    (∀ i j, 0 ≤ d.between i j ∧ d.between i j ≤ 1) ∧
    (∀ w, ∀ i ∈ d.orders w, ∀ j ∈ d.orders w, d.release i=d.release j → i=j)
  feasible := fun d x => (∀ w, feasible d x w) ∧ ∀ w v, firstObs d w=firstObs d v → starts d x w=starts d x v
  observe := fun d x w i => if i ∈ d.orders w then some (x.job w i) else none
  value := fun d x => ∑ w, d.probability w*(∑ i ∈ d.orders w, max 0 (((x.job w i).depart.val:ℝ)-d.release i-d.promise))
  sense := .min
theorem preparationPrecedesDeparture {p : Parameter} {d : Input p} {x : Decision p} {w : W p} (h : feasible d x w)
    {i : I p} (hi : i ∈ d.orders w) : (x.job w i).start.val+1 ≤ (x.job w i).depart.val := (h.1 i hi).2.2.1

end
end TwoWaveKitchen
