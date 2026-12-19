import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MatrixReview
open BigOperators
abbrev MatrixN (n : ℕ) := Fin n → Fin n → ℝ
def symmetric {n} (x : MatrixN n) := ∀ i j, x i j = x j i
-- Column-space dimension at most one: all columns lie in the span of one vector.
def rankLE1 {n} (x : MatrixN n) := ∃ a b : Fin n → ℝ, ∀ i j, x i j = a i * b j
def minors {n} (x : MatrixN n) := ∀ i k j l, x i j * x k l = x i l * x k j
def diagonal {n} (x : MatrixN n) := ∀ i, 0 ≤ x i i
def gram {n} (x : MatrixN n) := ∃ a : Fin n → ℝ, ∀ i j, x i j = a i * a j
def quadratic {n} (x : MatrixN n) (v : Fin n → ℝ) := ∑ i, ∑ j, v i * x i j * v j
def psd {n} (x : MatrixN n) := ∀ v, 0 ≤ quadratic x v

theorem rankMinors {n} {x : MatrixN n} (h : rankLE1 x) : minors x := by
  obtain ⟨a,b,H⟩ := h
  intro i k j l
  simp only [H]
  ring

theorem diagonalOfPSD {n} {x : MatrixN n} (h : psd x) : diagonal x := by
  intro i
  specialize h (fun j => if j = i then 1 else 0)
  simpa [quadratic, ite_mul, mul_ite] using h

theorem gramOfMinors {n} {x : MatrixN n} (hs : symmetric x)
    (hm : minors x) (hd : diagonal x) : gram x := by
  classical
  by_cases hp : ∃ k, 0 < x k k
  · obtain ⟨k,hk⟩ := hp
    let r := Real.sqrt (x k k)
    have hsq : r ^ 2 = x k k := Real.sq_sqrt (le_of_lt hk)
    refine ⟨fun i => x i k / r, ?_⟩
    intro i j
    have h := hm i k j k
    rw [hs k j] at h
    field_simp
    nlinarith [h,congrArg (fun z : ℝ => x i j * z) hsq]
  · refine ⟨fun _ => 0, ?_⟩
    intro i j
    have hi : x i i = 0 := le_antisymm (le_of_not_gt (fun t => hp ⟨i,t⟩)) (hd i)
    have h := hm i j i j
    rw [hi, hs j i] at h
    have hz : x i j * x i j = 0 := by simpa using h.symm
    simpa using (mul_eq_zero.mp hz).elim id id

theorem gramPSD {n} {x : MatrixN n} (h : gram x) : psd x := by
  obtain ⟨a,ha⟩ := h
  intro v
  have eq : quadratic x v = (∑ i, v i * a i) * ∑ j, v j * a j := by
    unfold quadratic
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ha]
    ring
  rw [eq]
  exact mul_self_nonneg _

def pairing {n} (c x : MatrixN n) := ∑ i, ∑ j, c i j * x i j
theorem signedInteger (v : ℝ) :
    (∃ t : ℤ, v = t) ↔ (∃ n : ℕ, v = n) ∨ (∃ n : ℕ, -v = n) := by
  constructor
  · rintro ⟨z,rfl⟩
    cases z with
    | ofNat n => exact Or.inl ⟨n,rfl⟩
    | negSucc n => exact Or.inr ⟨n+1,by simp⟩
  · rintro (⟨n, h⟩ | ⟨n,h⟩)
    · exact ⟨(n : ℤ),by simpa using h⟩
    · exact ⟨-(n : ℤ),by push_cast; linarith⟩
def graph {n m} (a : Fin m → MatrixN n) (b : Fin m → ℝ) (c x : MatrixN n)
    (z : ℝ) (restr : MatrixN n → Prop) :=
  (∀ i j, ∃ t : ℤ, x i j = t) ∧ (∀ i, pairing (a i) x = b i) ∧
    symmetric x ∧ restr x ∧ z = pairing c x
theorem wholeMinors {n m} (a : Fin m → MatrixN n) (b : Fin m → ℝ)
    (c x : MatrixN n) (z : ℝ) :
    graph a b c x z (fun X => rankLE1 X ∧ psd X) ↔
    graph a b c x z (fun X => minors X ∧ diagonal X) := by
  constructor
  · rintro ⟨hi,hb,hs,⟨hr,hp⟩,hz⟩
    exact ⟨hi,hb,hs,⟨rankMinors hr,diagonalOfPSD hp⟩,hz⟩
  · rintro ⟨hi,hb,hs,⟨hm,hd⟩,hz⟩
    have hg := gramOfMinors hs hm hd
    obtain ⟨v,hv⟩ := hg
    exact ⟨hi,hb,hs,⟨⟨v,v,hv⟩,gramPSD ⟨v,hv⟩⟩,hz⟩
theorem wholeGram {n m} (a : Fin m → MatrixN n) (b : Fin m → ℝ)
    (c x : MatrixN n) (z : ℝ) :
    graph a b c x z (fun X => rankLE1 X ∧ psd X) ↔
    graph a b c x z (fun X => gram X ∧ psd X) := by
  constructor
  · rintro ⟨hi,hb,hs,⟨hr,hp⟩,hz⟩
    exact ⟨hi,hb,hs,⟨gramOfMinors hs (rankMinors hr) (diagonalOfPSD hp),hp⟩,hz⟩
  · rintro ⟨hi,hb,hs,⟨⟨v,hv⟩,hp⟩,hz⟩
    exact ⟨hi,hb,hs,⟨⟨v,v,hv⟩,hp⟩,hz⟩
theorem zeroBoundary {n m} (a : Fin m → MatrixN n) (b : Fin m → ℝ)
    (c : MatrixN n) :
    graph a b c (fun _ _ => 0) 0 (fun X => rankLE1 X ∧ psd X) ↔ ∀ i, b i = 0 := by
  constructor
  · intro h i
    simpa [pairing] using (h.2.1 i).symm
  · intro H
    refine ⟨fun _ _ => ⟨0,by simp⟩,fun i => ?_,fun _ _ => rfl,?_,?_⟩
    · simp [pairing,H]
    · exact ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => by simp⟩, fun v => by simp [quadratic]⟩
    · simp [pairing]
#print axioms wholeMinors
#print axioms signedInteger
#print axioms wholeGram
#print axioms zeroBoundary
end MatrixReview
