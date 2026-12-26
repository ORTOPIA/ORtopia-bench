import Proof
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Exact487
open scoped BigOperators ENNReal
open MeasureTheory

variable {p : GParam}
abbrev Period (p : GParam) := Fin p.periods
abbrev Path (p : GParam) := Period p → ℝ

def sumBefore {n : ℕ} {A : Type} [AddCommMonoid A] (a : Fin n → A) (j : ℕ) :=
  ∑ i : Fin n, if i.val < j then a i else 0

theorem stepSum {n : ℕ} {A : Type} [AddCommMonoid A] (a : Fin n → A) (j : Fin n) :
    sumBefore a (j.val+1) = sumBefore a j.val + a j := by
  have splitRow (i : Fin n) :
      (if i.val < j.val+1 then a i else 0) =
        (if i.val < j.val then a i else 0) + (if i=j then a i else 0) := by
    by_cases h : i=j
    · subst i
      simp
    · have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
      have hlt : i.val < j.val+1 ↔ i.val < j.val := by omega
      simp [h,hlt]
  unfold sumBefore
  simp only [splitRow,Finset.sum_add_distrib]
  simp

def request (x : GPlan p) (w : Path p) (i : Period p) : ℕ :=
  if x.price i w ≤ w i then 1 else 0
def stock (d : GInput p) (x : GPlan p) (w : Path p) (j : ℕ) : ℕ :=
  d.units - sumBefore (request x w) j
def sold (d : GInput p) (x : GPlan p) (w : Path p) (i : Period p) : ℕ :=
  if 0 < stock d x w i.val ∧ x.price i w ≤ w i then 1 else 0
def income (d : GInput p) (x : GPlan p) (w : Path p) (i : Period p) : ℝ :=
  x.price i w * (sold d x w i : ℝ)
def debt (d : GInput p) (x : GPlan p) (w : Path p) (j : ℕ) : ℝ :=
  d.debt - sumBefore (income d x w) j

theorem run (d : GInput p) (x : GPlan p) (w : Path p) :
    stock d x w 0 = d.units ∧ debt d x w 0 = d.debt ∧
    ∀ i : Period p,
      stock d x w (i.val+1) = stock d x w i.val - sold d x w i ∧
      debt d x w (i.val+1) = debt d x w i.val - x.price i w * (sold d x w i : ℝ) := by
  refine ⟨by simp [stock,sumBefore],by simp [debt,sumBefore],?_⟩
  intro i
  constructor
  · change d.units - sumBefore (request x w) (i.val+1) = _
    rw [stepSum,Nat.sub_add_eq]
    change stock d x w i.val - request x w i = _
    by_cases h : 0 < stock d x w i.val
    · simp [sold,h,request]
    · have hn : stock d x w i.val = 0 := Nat.eq_zero_of_not_pos h
      simp [hn]
  · unfold debt
    rw [stepSum,sub_add_eq_sub_sub]
    rfl

theorem value (d : GInput p) (x : GPlan p) :
    (submitted p).value d x =
      ∫⁻ w, ENNReal.ofReal (max (-debt d x w p.periods) 0) ∂d.joint := by
  change (∫⁻ w, ENNReal.ofReal (max ((∑ i : Period p, if
    ((∑ j : Period p, if j.val < i.val ∧ w j ≥ x.price j w then (1:ℝ) else 0) <
       (d.units:ℝ) ∧ w i ≥ x.price i w) then x.price i w else 0) - d.debt) 0) ∂d.joint) = _
  apply congrArg (MeasureTheory.lintegral d.joint)
  funext w
  have last : sumBefore (income d x w) p.periods = ∑ i : Period p, income d x w i := by
    apply Finset.sum_congr rfl
    exact fun i _ => if_pos i.isLt
  unfold debt
  rw [last,neg_sub]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun z : ℝ => max (z - d.debt) 0)
  apply Finset.sum_congr rfl
  intro i _
  have count : (∑ j : Period p, if j.val < i.val ∧ w j ≥ x.price j w then (1:ℝ) else 0) =
      ((sumBefore (request x w) i.val : ℕ) : ℝ) := by
    simp only [sumBefore,request,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ge_iff_le]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val < i.val <;> simp [h]
  rw [count]
  simp only [income,sold,stock,Nat.cast_lt,Nat.sub_pos_iff_lt,ge_iff_le]
  by_cases h : sumBefore (request x w) i.val < d.units ∧ x.price i w ≤ w i <;> simp [h]

theorem result (p : GParam) :
    PlanGraph.Equivalent (complete p) (submitted p) ∧
    ∀ (d : GInput p) (x : GPlan p),
      (submitted p).value d x = ∫⁻ w, ENNReal.ofReal (max (-debt d x w p.periods) 0) ∂d.joint :=
  ⟨debtUnrestricted p,fun d x => value d x⟩
end Exact487
end
#check Exact487.run
#print axioms Exact487.run
#check Exact487.result
#print axioms Exact487.result
