import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  physicians : Nat
  hospitals : Nat
abbrev I (p : Parameter) := Fin p.physicians
abbrev S (p : Parameter) := Fin p.hospitals
abbrev Demand (p : Parameter) := S p → Nat
abbrev Bill (p : Parameter) := S p → ℝ
abbrev Call (p : Parameter) := I p → S p → Bool
structure Input (p : Parameter) where
  available : I p → Bool
  eligible : I p → S p → Bool
  priority : I p → I p → Bool
  regularHours : ℝ
  callHours : ℝ
  calledFee : ℝ
  idleCallFee : ℝ
  overtime : ℝ
  idleTime : ℝ
  forecast : S p → ℝ
  deviation : S p → ℝ
  budget : ℝ
  lowSlope : ℝ
  highSlope : ℝ
  lowOffset : S p → ℝ
  highOffset : S p → ℝ
structure Plan (p : Parameter) where
  regular : I p → S p → Bool
  onCall : I p → Bool
abbrev Value (_ : Parameter) := ℝ

private def bit (b : Bool) : ℝ := if b then 1 else 0
private def admissible {p : Parameter} (d : Input p) (n : Demand p) : Prop :=
  ∃ f : S p → ℝ, (∀ s, (n s : ℝ) = d.forecast s + f s * d.deviation s ∧ |f s| ≤ 1) ∧
    (∑ s, |f s|) ≤ d.budget
private def low {p : Parameter} (d : Input p) (n : Demand p) (s : S p) : ℝ :=
  d.lowSlope * (n s : ℝ) + d.lowOffset s
private def high {p : Parameter} (d : Input p) (n : Demand p) (s : S p) : ℝ :=
  d.highSlope * (n s : ℝ) + d.highOffset s
private def validCall {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) : Prop :=
  (∀ i s, bit (q i s) ≤ bit (x.onCall i)) ∧
  (∀ i j s, bit (q j s) ≤ bit (q i s) + 1 - bit (d.priority i j)) ∧
  (∀ i, (∑ s, bit (q i s)) ≤ 1)
private def callCost {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) : ℝ :=
  d.calledFee * (∑ i, ∑ s, bit (q i s)) +
  d.idleCallFee * ∑ i, (bit (x.onCall i) - ∑ s, bit (q i s))
private def billCost {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) (b : Bill p) : ℝ :=
  ∑ s, let hrs := ∑ i, (d.regularHours * bit (x.regular i s) + d.callHours * bit (q i s))
       d.overtime * max (b s - hrs) 0 + d.idleTime * max (hrs - b s) 0
-- The extrema are attained: the demand and call sets are finite and nonempty;
-- the continuous bill cost is optimized on a nonempty closed bounded box.
private def maximumValue (s : Set ℝ) : ℝ :=
  Classical.epsilon (fun v : ℝ => v ∈ s ∧ ∀ z ∈ s, z ≤ v)
private def minimumValue (s : Set ℝ) : ℝ :=
  Classical.epsilon (fun v : ℝ => v ∈ s ∧ ∀ z ∈ s, v ≤ z)
private def worstBill {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) (n : Demand p) : ℝ :=
  maximumValue {v : ℝ | ∃ b : Bill p, (∀ s, low d n s ≤ b s ∧ b s ≤ high d n s) ∧ v = billCost d x q b}
private def bestCall {p : Parameter} (d : Input p) (x : Plan p) (n : Demand p) : ℝ :=
  minimumValue {v : ℝ | ∃ q : Call p, validCall d x q ∧ v = callCost d x q + worstBill d x q n}

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.regularHours ∧ 0 ≤ d.callHours ∧ 0 ≤ d.calledFee ∧
    0 ≤ d.idleCallFee ∧ 0 ≤ d.overtime ∧ 0 ≤ d.idleTime ∧
    (∀ s, 0 ≤ d.forecast s ∧ 0 ≤ d.deviation s) ∧
    0 ≤ d.budget ∧ d.budget ≤ p.hospitals ∧ (∃ n, admissible d n) ∧
    (∀ n, admissible d n → ∀ s, 0 ≤ low d n s ∧ low d n s ≤ high d n s)
  feasible := fun d x =>
    (∀ i s, bit (x.regular i s) ≤ bit (d.available i) * bit (d.eligible i s)) ∧
    (∀ i, bit (x.onCall i) ≤ ∑ s, bit (d.available i) * bit (d.eligible i s)) ∧
    (∀ i j, bit (x.onCall j) ≤ bit (x.onCall i) + 1 - bit (d.priority i j)) ∧
    (∀ i, bit (x.onCall i) + (∑ s, bit (x.regular i s)) ≤ 1)
  observe := fun _ x => x
  value := fun d x => maximumValue {v : ℝ | ∃ n : Demand p, admissible d n ∧ v = bestCall d x n}
  sense := .min
end
end WholeReference
