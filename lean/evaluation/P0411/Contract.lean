import Pilot
import Mathlib.Algebra.BigOperators.Fin

namespace Contract
open ModelJudge Pilot
open scoped BigOperators

/-- Finite transportation totals have a single associative, commutative
addition with identity zero. Other numeric operations keep the pilot interface. -/
structure Scalars where
  R : Type
  additive : AddCommMonoid R
  one : OfNat R 1
  sub : Sub R
  mul : Mul R
  le : LE R
  lt : LT R

def Scalars.numbers (s : Scalars) : Numbers :=
  letI := s.additive
  ⟨s.R, inferInstance, s.one, inferInstance, s.sub, s.mul, s.le, s.lt⟩

structure Parameter where
  scalars : Scalars
  order : Nat
  path : Nat
  leg : Nat

abbrev Parameter.num (p : Parameter) : Numbers := p.scalars.numbers

private theorem sum_eq_univ {R : Type} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    Pilot.sum n f = ∑ i, f i := by
  induction n with
  | zero => exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun v => v + f (Fin.last n)) (ih (fun i => f i.castSucc))

/-- Swapping the two finite sums moves a mask that depends only on the
second index outside the inner sum, including when either axis is empty. -/
theorem sum_mask_swap (p : Parameter) (m n : Nat) (keep : Fin n → Bool)
    (f : Fin m → Fin n → p.num.R) :
    Pilot.sum m (fun i => Pilot.sum n (fun j => if keep j = true then f i j else 0)) =
      Pilot.sum n (fun j => if keep j = true then Pilot.sum m (fun i => f i j) else 0) := by
  letI : AddCommMonoid p.num.R := p.scalars.additive
  simp only [sum_eq_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : keep j = true <;> simp [h]

structure Data (p : Parameter) where
  demand : Fin p.order → p.num.R
  income : Fin p.order → p.num.R
  cost : Fin p.order → Fin p.path → p.num.R
  penalty : Fin p.order → p.num.R
  capacity : Fin p.leg → p.num.R
  uses : Fin p.leg → Fin p.path → Bool

structure Decision (p : Parameter) where
  flow : Fin p.order → Fin p.path → p.num.R
  shortage : Fin p.order → p.num.R

abbrev Plan (p : Parameter) := (Fin p.order → Fin p.path → p.num.R) × (Fin p.order → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  balance : Data p → Decision p → Prop
  capacityRule : Data p → Decision p → Prop
  flowDomain : Data p → Decision p → Prop
  shortDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.balance d x ∧ m.capacityRule d x ∧ m.flowDomain d x ∧ m.shortDomain d x ∧ m.extra d x
  observe := fun _ x => (x.flow, x.shortage)
  value := m.objective
  sense := m.sense

end Contract
