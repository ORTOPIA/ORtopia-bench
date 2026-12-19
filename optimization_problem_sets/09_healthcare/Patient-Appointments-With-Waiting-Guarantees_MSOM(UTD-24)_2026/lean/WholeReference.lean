import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

abbrev Parameter := Nat
abbrev I (p : Parameter) := Fin p
abbrev B (p : Parameter) := Fin (p+1)
structure Input (p : Parameter) where
  showups : Nat
  horizon : ℝ
  bigM : ℝ
  idleCost : B p → ℝ
  overtimeCost : ℝ
  duration : I p → ℝ
  waitBound : I p → ℝ
structure Plan (p : Parameter) where
  upper : ℝ
  assigned : I p → I p → Bool
  appointment : B p → ℝ
  -- Slot zero is the fixed completion before the first patient.
  complete : B p → B p → ℝ
  gap : B p → B p → ℝ
  overtime : B p → ℝ
  branch : B p → I p → Bool
  attends : B p → I p → I p → Bool
  compare : B p → I p → I p → Bool
  breakpoint : B p → I p → B p → Bool
  patientBreak : B p → I p → B p → Bool
  threshold : I p → I p → ℝ
  remainder : I p → I p → I p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def atPosition {p : Parameter} (x : Plan p) (label : B p) (i : I p) : ℝ :=
  ∑ j, bit (x.attends label i j)
private def patientPresent {p : Parameter} (x : Plan p) (label : B p) (j : I p) : ℝ :=
  ∑ i, bit (x.attends label i j)
private def served {p : Parameter} (d : Input p) (x : Plan p) (label : B p) (i : I p) : ℝ :=
  ∑ j, bit (x.attends label i j) * d.duration j
private def weightedService {p : Parameter} (d : Input p) (x : Plan p) (label : B p) (j : I p) : ℝ :=
  ∑ l, d.idleCost l * bit (x.patientBreak label j l) * d.duration j
private def scheduledValue {p : Parameter} (x : Plan p) (i : I p) (v : I p → ℝ) : ℝ :=
  ∑ j, bit (x.assigned i j) * v j

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 1 ≤ p ∧ d.showups ≤ p ∧ 0 ≤ d.horizon ∧ 0 < d.bigM ∧
    (∀ l, 0 ≤ d.idleCost l) ∧ 0 ≤ d.overtimeCost ∧ (∀ j, 0 ≤ d.duration j ∧ 0 ≤ d.waitBound j)
  feasible := fun d x =>
    (∀ b : B p, (∑ i : B p, if 0 < i.val ∧ i ≤ b then d.idleCost i * x.gap b i else 0) +
      d.overtimeCost * x.overtime b ≤ x.upper ∧ x.complete b 0 = 0 ∧ 0 ≤ x.overtime b) ∧
    (∀ b i : B p, x.appointment i - x.complete b i ≤ x.gap b i ∧ 0 ≤ x.gap b i ∧ 0 ≤ x.complete b i) ∧
    (∀ b (i : I p),
      let service := served d x b i
      let planned := x.appointment i.castSucc
      let prior := x.complete b i.castSucc
      let finish := x.complete b i.succ
      let z := bit (x.branch b i)
      planned + service ≤ finish ∧ prior + service ≤ finish ∧
      finish ≤ planned + service + d.bigM*z ∧ finish ≤ prior + service + d.bigM*(1-z)) ∧
    (∀ b : I p, x.appointment b.castSucc + (∑ i : I p, if b ≤ i then served d x b.castSucc i else 0) -
      d.horizon ≤ x.overtime b.castSucc) ∧
    (∀ b i j, bit (x.attends b i j) ≤ bit (x.assigned i j)) ∧
    (∀ b, (∑ i, atPosition x b i) = (d.showups : ℝ)) ∧
    (∀ (b : B p) (i : I p), (p ≤ b.val+d.showups → b.val ≤ i.val → atPosition x b i = 1) ∧
      (b.val+d.showups < p → i.val < b.val → atPosition x b i = 0)) ∧
    (∀ b j k,
      let w := bit (x.compare b j k)
      let a := patientPresent x b j
      let c := patientPresent x b k
      c - a ≤ w ∧ w ≤ 1-a ∧ w ≤ c ∧
      (p ≤ b.val+d.showups → weightedService d x b k - weightedService d x b j ≤ d.bigM*(1-w)) ∧
      (b.val+d.showups < p → d.duration k - d.duration j ≤ d.bigM*(1-w))) ∧
    (∀ b i (l : I p), bit (x.breakpoint b i l.castSucc) ≤ d.bigM*x.gap b l.castSucc ∧
      (∑ k : I p, if i ≤ k ∧ k < l then x.gap b k.castSucc else 0) ≤ d.horizon*(1-bit (x.breakpoint b i l.castSucc))) ∧
    (∀ b i, (∑ l : B p, if l.val < i.val then bit (x.breakpoint b i l) else 0) = 0 ∧
      (∑ l : B p, if i.val ≤ l.val then bit (x.breakpoint b i l) else 0) = 1) ∧
    (∀ b i j l, -1 + bit (x.assigned i j) + bit (x.breakpoint b i l) ≤ bit (x.patientBreak b j l)) ∧
    (∀ i l : I p, l < i →
      let allowance := scheduledValue x i d.waitBound
      let difference := x.appointment l.castSucc - x.appointment i.castSucc
      (i.val-l.val+1 ≤ d.showups →
       difference + (∑ h : I p, if l ≤ h ∧ h < i then scheduledValue x h d.duration else 0) ≤ allowance) ∧
      (d.showups < i.val-l.val+1 → difference + ((d.showups : ℝ)-1)*x.threshold i l +
        (∑ h : I p, if l ≤ h ∧ h < i then x.remainder i l h else 0) ≤ allowance)) ∧
    (∀ i l h, scheduledValue x h d.duration ≤ x.threshold i l + x.remainder i l h ∧
      0 ≤ x.threshold i l ∧ 0 ≤ x.remainder i l h) ∧
    (∀ i, (∑ j, bit (x.assigned i j)) = 1) ∧ (∀ j, (∑ i, bit (x.assigned i j)) = 1) ∧
    (∀ b j, (∑ l, bit (x.patientBreak b j l)) = 1) ∧ x.appointment 0 = 0 ∧
    x.appointment (Fin.last _) = d.horizon ∧ (∀ i, 0 ≤ x.appointment i)
  observe := fun _ x => x
  value := fun _ x => x.upper
  sense := .min
end
end WholeReference
