import ModelJudge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  later : Nat
  patientTypes : Nat
  observations : Nat
abbrev Slot (p : Parameter) := Fin (p.later+1)
abbrev Later (p : Parameter) := Fin p.later
abbrev Kind (p : Parameter) := Fin p.patientTypes
abbrev Sample (p : Parameter) := Fin p.observations
structure Input (p : Parameter) where
  count : Kind p → Nat
  horizon : Nat
  beta : ℝ
  radius : ℝ
  exponent : ℝ
  tolerance : Kind p → ℝ
  sample : Slot p → Kind p → Sample p → ℝ

structure Plan (p : Parameter) where
  patient : Slot p → Kind p
  time : Slot p → Nat
structure Raw (p : Parameter) extends Plan p where
  eta : Later p → ℝ
  gamma : Later p → Sample p → ℝ
  etaOvertime : ℝ
  gammaOvertime : Sample p → ℝ
abbrev Value (_ : Parameter) := ℝ

def accept {p : Parameter} (d : Input p) : Prop :=
  0 < p.patientTypes ∧ 0 < p.observations ∧ 0 < d.horizon ∧ (∀ j, 0 < d.count j) ∧
  (∑ j, d.count j) = p.later+1 ∧ 0 < d.beta ∧ d.beta ≤ 1 ∧ 0 ≤ d.radius ∧ 1 ≤ d.exponent

def empirical {p : Parameter} (d : Input p) (eta base : ℝ) (gamma : Sample p → ℝ) : ℝ :=
  (1-1/d.beta)*eta - base + (1/((p.observations : ℝ)*d.beta))*(∑ n, gamma n)

def serviceSum {p : Parameter} (d : Input p) (x : Raw p) (t : Slot p) (stop : Nat) (n : Sample p) : ℝ :=
  ∑ l : Slot p, if t.val ≤ l.val ∧ l.val < stop then d.sample l (x.patient l) n else 0

def feasible {p : Parameter} (d : Input p) (x : Raw p) : Prop :=
  (∀ j, (∑ l, if x.patient l = j then 1 else 0 : Nat) = d.count j) ∧
  (∀ l, x.time l ≤ d.horizon) ∧ (∀ a b, a ≤ b → x.time a ≤ x.time b) ∧
  (∀ i : Later p,
    empirical d (x.eta i) (x.time i.succ) (x.gamma i) ≤
      d.tolerance (x.patient i.succ) - (d.radius/d.beta)*
        Real.rpow (i.succ.val : ℝ) ((d.exponent-1)/d.exponent)) ∧
  (∀ (i : Later p) n t, t < i.succ → (x.time t : ℝ) + serviceSum d x t i.succ.val n ≤ x.gamma i n) ∧
  (∀ i n, (x.time i.succ : ℝ) ≤ x.gamma i n) ∧ (∀ i n, x.eta i ≤ x.gamma i n) ∧
  (∀ n, (d.horizon : ℝ) ≤ x.gammaOvertime n) ∧
  (∀ n t, (x.time t : ℝ) + serviceSum d x t (p.later+1) n ≤ x.gammaOvertime n) ∧
  (∀ n, x.etaOvertime ≤ x.gammaOvertime n)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := accept
  feasible := feasible
  observe := fun _ x => x.toPlan
  value := fun d x => empirical d x.etaOvertime d.horizon x.gammaOvertime
  sense := .min
end
end WholeReference
