import InterfaceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open WholeReference
noncomputable section
namespace RegretAudit
-- Test the old separating example r > 1 against minimization, not equality
-- of the epigraphs. This lemma has the revenue bounds as explicit hypotheses.
def within {p : Parameter} (d : Input p) (x : Plan p) :=
  ∀ c, 0 < d.benchmark c ∧ 0 ≤ revenue d x c ∧ revenue d x c ≤ d.benchmark c
theorem noLossFromClipping {p : Parameter} (d : Input p) (x : Plan p)
    (c : p.Curve) (h : within d x) (r : ℝ) (hr : upper d x r) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ upper d x s ∧ s ≤ r := by
  have h0 : 0 ≤ r := le_trans (sub_nonneg.mpr ((div_le_one (h c).1).mpr (h c).2.2)) (hr c)
  refine ⟨min 1 r,le_min zero_le_one h0,min_le_left _ _,?_,min_le_right _ _⟩
  intro a
  exact le_min (sub_le_self _ (div_nonneg (h a).2.1 (h a).1.le)) (hr a)
-- Probe a second, independent edge: the submitted history test compares
-- strict prefixes of demand AND prices. This does not guarantee that the
-- recursion is executable from the observed counts.
def quote (flag : Bool) (t : ℝ) := 1 + (if flag then 2 else 1)*t
def replay (f : ℝ → ℝ) (t : ℝ) := if t = 0 then 1 else 2*f (t/2)-1
theorem selfReads (a : Bool) (t : ℝ) : quote a t = replay (quote a) t := by
  unfold replay
  by_cases h : t = 0
  · subst t; simp [quote]
  · rw [if_neg h]
    unfold quote
    ring
theorem ambiguity :
    (∀ a : Bool, quote a 0 = 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      1 ≤ quote a t ∧ quote a t ≤ 3 ∧ quote a t = replay (quote a) t) ∧
    (∀ a b : Bool, ∀ t : ℝ, 0 ≤ t →
      (∀ s, 0 ≤ s → s < t → quote a s = quote b s) → quote a t = quote b t) ∧
    quote false 1 ≠ quote true 1 ∧
    ¬∃ f : ℝ → (ℝ → ℝ) → ℝ, ∀ a : Bool, f 1 (fun _ => 0) = quote a 1 := by
  refine ⟨?_,?_,by norm_num [quote],?_⟩
  · intro a
    refine ⟨by simp [quote],?_⟩
    intro t ht
    exact ⟨by cases a <;> simp [quote] <;> linarith [ht.1],
      by cases a <;> simp [quote] <;> linarith [ht.2],selfReads a t⟩
  · intro a b t ht h
    rcases ht.eq_or_lt with e|e
    · rw [←e];simp [quote]
    rw [selfReads a t,selfReads b t]
    unfold replay
    rw [h (t/2) (by linarith) (by linarith)]
  · rintro ⟨f,h⟩
    have eq := (h false).symm.trans (h true)
    norm_num [quote] at eq
#print axioms noLossFromClipping
#print axioms ambiguity
end RegretAudit
end
