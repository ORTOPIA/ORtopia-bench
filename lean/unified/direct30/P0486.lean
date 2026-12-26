open WholeReference MeasureTheory
open scoped ENNReal
namespace Observability
-- The comparison below tests the richer event log against the public
-- sale-only policy. It does not replace the public filtration.
abbrev Event := ℝ × ℝ × Bool
abbrev EventPolicy := ℝ → List Event → ℝ
def purchases (h : List Event) : List Sale :=
  (h.filter (fun e => e.2.2)).map (fun e => (e.1,e.2.1))
def visit (capacity : ℝ) (quote : EventPolicy) (t willingness : ℝ) (past : List Event) : List Event :=
  let price := quote t past
  let sold := decide (((purchases past).length+1 : Nat) ≤ capacity ∧ price ≤ willingness)
  past ++ [(t,price,sold)]
noncomputable section

-- Ask 2 for the first unit of time. From time 1 onward use 1/2 if
-- an arrival was observed before the review, 2 otherwise.
def review (h : List Event) : ℝ := if h.isEmpty then 2 else 1/2
def oldPrice : EventPolicy := fun _ _ => 2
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
end
end Observability
-- On the public sale history the cash ledger equals the current integrand.
def ledger (d : Input p) (x : Plan p) (w : WholeReference.Path) :=
  let s := sales d x w
  revenueThrough s d.horizon - ∑ i, (d.salesPenalty i *
    max (target (d.salesTarget i) - salesThrough s (d.deadline i)) 0 +
    d.cashPenalty i * max (target (d.cashTarget i) - revenueThrough s (d.deadline i)) 0)
theorem sameCashFlow (d : Input p) (x : Plan p) (w : WholeReference.Path) :
    profit d x w = ledger d x w := rfl
def score (d : Input p) (x : Plan p) := ∫ w, ledger d x w ∂d.law
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := by
  change (∫ w, profit d x w ∂d.law) = _
  rw [funext (sameCashFlow d x)]
  rfl
def rows (d : Input p) (x : Plan p) := admissible d x ∧ Integrable (ledger d x) d.law
theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x := by
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  have hS : profit d x = ledger d x := funext (sameCashFlow d x)
  rw [← hS]
  exact h.1

