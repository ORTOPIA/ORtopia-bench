import Submission
import CheckSubmission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference MeasureTheory
open scoped ENNReal
namespace Observability
noncomputable section

-- Ask 2 for the first unit of time. From time 1 onward use 1/2 if
-- an arrival was observed before the review, 2 otherwise.
def review (h : List Event) : ℝ := if h.isEmpty then 2 else 1/2
def oldPrice : Policy := fun _ _ => 2
def newVisit (h : List Event) : List Event :=
  visit 1 (fun _ r => review r) (3/2) (3/4) h
def missed (t v : ℝ) := visit 1 oldPrice t v []

theorem noSalesOnlyImplementation (t v : ℝ) (ht : 0 < t) (ht' : t < 1) (hv : v ≤ 1) :
    purchases (missed t v) = purchases [] ∧
    (¬∃ f : List Sale → ℝ, f (purchases (missed t v)) = review (missed t v) ∧
      f (purchases []) = review []) ∧
    purchases (newVisit (missed t v)) = [((3:ℝ)/2, (1:ℝ)/2)] ∧
    purchases (newVisit []) = [] ∧
    revenueThrough (purchases (newVisit (missed t v))) 2 = 1/2 ∧
    revenueThrough (purchases (newVisit [])) 2 = 0 := by
  have h : ¬(2:ℝ) ≤ v := by linarith
  norm_num [newVisit,missed,visit,oldPrice,review,purchases,h,revenueThrough]
  all_goals rintro f hf hg; linarith

def firstBy (t : ℝ) : Set WholeReference.Path := {w | (w 0).1 ≤ t ∧ (w 0).2 ≤ 1}
theorem waitMass {p : Parameter} (d : Input p) (h : processLaw d) (hc : d.cdf 1 = 1) (t : ℝ) :
    d.law (firstBy t) = ENNReal.ofReal (waitCDF d.rate t) := by
  simpa [firstBy,hc] using h.2.1 ({0} : Finset Nat) (fun _ => t) (fun _ => 1)
theorem positiveWindow {p : Parameter} (d : Input p) (h : processLaw d)
    (hc : d.cdf 1 = 1) (hr : 0 < d.rate) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < d.law (firstBy b \ firstBy a) := by
  have step : d.law (firstBy a) < d.law (firstBy b) := by
    rw [waitMass d h hc,waitMass d h hc]
    have hb := ha.trans_lt hab
    have hba : Real.exp (-d.rate*b) < Real.exp (-d.rate*a) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hr))
    simp only [waitCDF,if_neg (not_lt.mpr ha),if_neg (not_lt.mpr hb.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ha)))).mpr
      (sub_lt_sub_left hba 1)
  by_contra bad
  have hz := le_of_not_gt bad
  have sub : firstBy b ⊆ firstBy a ∪ (firstBy b \ firstBy a) := by
    intro w hw
    by_cases hwa : w ∈ firstBy a
    · exact Or.inl hwa
    · exact Or.inr ⟨hw,hwa⟩
  exact step.not_le ((measure_mono sub).trans ((measure_union_le _ _).trans
    (by simpa using add_le_add (le_refl (d.law (firstBy a))) hz)))
theorem bothWindows {p : Parameter} (d : Input p) (h : processLaw d)
    (hc : d.cdf 1 = 1) (hr : 0 < d.rate) :
    0 < d.law (firstBy (1/2) \ firstBy 0) ∧ 0 < d.law (firstBy 2 \ firstBy 1) :=
  ⟨positiveWindow d h hc hr (by norm_num) (by norm_num),
    positiveWindow d h hc hr (by norm_num) (by norm_num)⟩
#print axioms noSalesOnlyImplementation
#print axioms bothWindows
end
end Observability
