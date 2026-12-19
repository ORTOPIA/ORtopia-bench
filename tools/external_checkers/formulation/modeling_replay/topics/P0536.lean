import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Appointment
noncomputable section
open BigOperators
-- A contains n+1 signed appointment times. The first term is constrained to zero.
-- p and next are sequences extended past the last real job; every theorem uses
-- only the first n entries. next i = A_(i+2) for zero-based i.
def completion (p : ℕ → ℕ) (next : ℕ → ℤ) : ℕ → ℤ
  | 0 => (p 0 : ℤ)
  | i+1 => max (next i) (completion p next i) + p (i+1)
def timing (p : ℕ → ℕ) (next : ℕ → ℤ) (n : ℕ) (C : ℕ → ℤ) :=
  C 0 = ↑(p 0) ∧ ∀ i, i+1 < n → C (i+1) =
    (if next i ≥ C i then next i else C i) + ↑(p (i+1))
theorem timingUnique {p next n C} (h : timing p next n C) :
    ∀ i, i < n → C i = completion p next i := by
  intro i
  induction i with
  | zero => intro _; exact h.1
  | succ i ih =>
    intro hi
    rw [h.2 i hi, ih (Nat.lt_of_succ_lt hi)]
    rw [completion]
    split <;> rename_i hle
    · rw [max_eq_left hle]
    · rw [max_eq_right (le_of_not_ge hle)]
def refCharge (o u d : ℝ) := o * max d 0 + u * max (-d) 0
def branch (o u d : ℝ) := if 0 ≤ d then o*d else u*(-d)
def signedGap (o u d : ℝ) := o*(d-min 0 d) + u*(-min 0 d)
theorem bothCosts (o u d : ℝ) :
    refCharge o u d = branch o u d ∧ refCharge o u d = signedGap o u d := by
  by_cases h : 0 ≤ d
  · simp [refCharge,branch,signedGap,h,max_eq_left h,
          max_eq_right (neg_nonpos.mpr h),min_eq_left h]
  · have hd := le_of_not_ge h
    simp [refCharge,branch,signedGap,h,max_eq_right hd,
          max_eq_left (neg_nonneg.mpr hd),min_eq_right hd]

def score {n N : ℕ} (cost : ℝ → ℝ → ℝ → ℝ) (o u : Fin n → ℝ) (next : ℕ → ℤ)
    (C : Fin N → ℕ → ℤ) := (∑ k, ∑ i, cost (o i) (u i) ((C k i : ℝ) - next i)) / N
theorem scheduleGraph {n N} (o u : Fin n → ℝ) (p : Fin N → ℕ → ℕ)
    (next : ℕ → ℤ) (z : ℝ) (cost : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ o u d, cost o u d = refCharge o u d) :
    z = score refCharge o u next (fun k => completion (p k) next) ↔
    ∃ C : Fin N → ℕ → ℤ, (∀ k, timing (p k) next n (C k)) ∧ z = score cost o u next C := by
  constructor
  · intro hz
    refine ⟨fun k => completion (p k) next,?_,?_⟩
    · intro k
      refine ⟨rfl,?_⟩
      intro i _
      dsimp only
      rw [completion]
      split <;> rename_i hle
      · rw [max_eq_left hle]
      · rw [max_eq_right (le_of_not_ge hle)]
    · simpa [score,hc] using hz
  · rintro ⟨C,h,hz⟩
    rw [hz]
    unfold score
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [hc,timingUnique (h k) i i.isLt]

theorem signedNatural (a : ℤ) :
    ∃ p q : ℕ, a = (p:ℤ) - q ∧ (p=0 ∨ q=0) := by
  cases a with
  | ofNat n => exact ⟨n,0,by simp,Or.inr rfl⟩
  | negSucc n => exact ⟨0,n+1,by change _ = (0 : ℤ) - ↑(n+1); rw [zero_sub]; rfl,Or.inl rfl⟩
#print axioms scheduleGraph
#print axioms bothCosts
#print axioms signedNatural
end
end Appointment
