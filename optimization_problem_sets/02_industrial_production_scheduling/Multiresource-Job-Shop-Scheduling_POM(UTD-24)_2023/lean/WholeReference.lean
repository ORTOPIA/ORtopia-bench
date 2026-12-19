import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/- Operations are numbered across the jobs in the supplied DAG. Sets of
   requirement groups may be dependent on the operation. Padding of Y is zero.
   The finite horizon justifies M as an input condition; equations (1)--(13)
   do not separately include a makespan cutoff. -/
structure Parameter where
  operations : Nat
  resources : Nat
  groups : Fin operations → Nat
abbrev O (p : Parameter) := Fin p.operations
abbrev R (p : Parameter) := Fin p.resources
abbrev G (p : Parameter) (i : O p) := Fin (p.groups i)
structure Input (p : Parameter) where
  allows : (i : O p) → G p i → R p → Bool
  predecessor : O p → O p → Bool
  duration : O p → R p → ℝ
  horizon : ℝ
  bigM : ℝ
structure Plan (p : Parameter) where
  choice : (i : O p) → G p i → R p → Bool
  start : O p → ℝ
  length : O p → ℝ
structure Raw (p : Parameter) extends Plan p where
  used : O p → R p → Bool
  order : O p → O p → R p → Bool
  makespan : ℝ
abbrev Value (_ : Parameter) := ℝ
private def nbit (b : Bool) : Nat := if b then 1 else 0
private def bit (b : Bool) : ℝ := (nbit b : ℝ)

private def common {p : Parameter} (d : Input p) (x : Raw p) : Prop :=
  (∀ i g r, x.choice i g r = true → d.allows i g r = true) ∧
  (∀ i g, (∑ r, nbit (x.choice i g r)) = 1) ∧
  (∀ i r, (∑ g, nbit (x.choice i g r)) = nbit (x.used i r)) ∧
  (∀ i g, (∑ r, d.duration i r * bit (x.choice i g r)) ≤ x.length i) ∧
  (∀ i, 0 ≤ x.start i ∧ 0 ≤ x.length i ∧ x.start i + x.length i ≤ x.makespan) ∧
  0 ≤ x.makespan ∧ ∀ i j, d.predecessor i j = true → x.start i + x.length i ≤ x.start j

private def pair {p : Parameter} (d : Input p) (i j : O p) (r : R p) : Prop :=
  i < j ∧ (∃ g, d.allows i g r = true) ∧ (∃ g, d.allows j g r = true)
private def disjointTime {p : Parameter} (d : Input p) (x : Raw p) : Prop :=
  ∀ i j r, pair d i j r → x.used i r = true → x.used j r = true →
    (x.order i j r = true → x.start i + x.length i ≤ x.start j) ∧
    (x.order i j r = false → x.start j + x.length j ≤ x.start i)
private def relaxation {p : Parameter} (d : Input p) (x : Raw p) : Prop :=
  ∀ i j r, pair d i j r →
    let a := bit (x.used i r)
    let b := bit (x.used j r)
    let e := bit (x.order i j r)
    x.start i + x.length i - d.bigM*(3-e-a-b) ≤ x.start j ∧
    x.start j + x.length j - d.bigM*(2+e-a-b) ≤ x.start i

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := fun d => 0 ≤ d.horizon ∧ 0 ≤ d.bigM ∧ (∀ i r, 0 ≤ d.duration i r) ∧
    (∃ rank : O p → Nat, ∀ i j, d.predecessor i j = true → rank i < rank j) ∧
    (∀ x : Raw p, common d x → x.makespan ≤ d.horizon → disjointTime d x → relaxation d x)
  feasible := fun d x => common d x ∧ relaxation d x
  observe := fun _ x => x.toPlan
  value := fun _ x => x.makespan
  sense := .min
end
end WholeReference
