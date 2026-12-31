"""Check for pure credit purchases even when cash is left over.

Use a uniform demand law and unit prices. At these prices the integral of
the tail is bounded by both the length of the sales window and one. The
all-credit response therefore achieves the global upper bound of zero.
Only the public plan is separated. No claim is made about optimal prices.
"""
import re


IMPORTS = ("Mathlib.MeasureTheory.Integral.SetIntegral", "Mathlib.MeasureTheory.Measure.Lebesgue.Basic",
           "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum")
_MODEL = re.compile(r"(?m)^abbrev Plan \(_ : Parameter\) := ([A-Za-z][A-Za-z0-9_]*)\.Plan\b")


def _wrapper(reference, compiled):
    model = _MODEL.search(reference)
    feasible = compiled.get("feasible", "")
    if (model and model[1] + ".model .uniformDescription" in reference
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and compiled.get("observe") == "x"
            and all(field in feasible for field in (
                ".cashQuantity", ".bankThreshold", ".totalThreshold", ".bankLoss", ".credit", "∫"))):
        return model[1]
    return None


def applicable(reference, compiled):
    return _wrapper(reference, compiled) is not None


def source(reference, compiled):
    ns = _wrapper(reference, compiled)
    if ns is None:
        raise ValueError("expected a uniform demand model with credit and cash quantities")
    return _PROOF.replace("@family@", ns)


# Uniform admission adapts field_trials_analytic. The two interval bounds
# and the global retailer comparison are checked against the submitted model.
_PROOF = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open @family@ MeasureTheory

private def a : GInput () := ⟨StieltjesFunction.id.measure.restrict (Set.Ioc 0 1),
  (Set.Ioc (0:ℝ) 1).indicator (fun _ => 1), 1, 1/2, 0, 1⟩

private def offer : Plan := ⟨⟨1,1⟩,⟨1,0,0,1⟩⟩

private def tailProb (z : ℝ) := (a.demand (Set.Ioi z)).toReal

private theorem tail_eq (z : ℝ) (hz : 0 ≤ z) : tailProb z = max (1-z) 0 := by
  unfold tailProb a
  rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_comm, Set.Ioc_inter_Ioi,
      StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal']
  simp [sup_eq_max,max_eq_right hz]

private theorem valid : (gold ()).accepts a := by
  let μ := StieltjesFunction.id.measure
  let ν := μ.restrict (Set.Ioc 0 1)
  have h : MeasureTheory.IsProbabilityMeasure ν := by
    constructor
    simp [ν,μ,MeasureTheory.Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]
  have tail : ∀ z : ℝ, 0 ≤ z → (ν (Set.Ioi z)).toReal = max (1-z) 0 := tail_eq
  have pos : ∀ z : ℝ, 0 ≤ z → 0 < (ν (Set.Ioi z)).toReal → z < 1 := by
    intro z hz ht
    rw [tail z hz] at ht
    exact sub_pos.mp ((lt_max_iff.mp ht).resolve_right (lt_irrefl _))
  refine ⟨⟨by norm_num [a],by norm_num [a,Set.mem_Icc],by norm_num [a,Set.mem_Icc],h,?_,?_,?_,?_,?_,?_⟩,by norm_num [a],by norm_num [a],1,zero_lt_one,?_⟩
  · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx => hx.1.le
  · exact measurable_const.indicator measurableSet_Ioc
  · apply Filter.eventually_of_forall
    intro x
    simp only [a,Set.indicator]
    split <;> norm_num
  · dsimp only [a]
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc,MeasureTheory.integrableOn_const]
    right
    rw [StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  · intro x
    simp only [a,MeasureTheory.Measure.restrict_apply measurableSet_Iic,MeasureTheory.setIntegral_indicator measurableSet_Ioc,MeasureTheory.setIntegral_const,smul_eq_mul,mul_one]
  · refine ⟨fun z => 1/(1-z),?_,?_⟩
    · intro u hu v hv huv
      have ht := pos v hv.1 hv.2
      exact one_div_le_one_div_of_le (sub_pos.mpr ht) (sub_le_sub_left huv 1)
    · have nz : ∀ᵐ x ∂μ, x ≠ (0:ℝ) := by
        rw [MeasureTheory.ae_iff]
        simp [μ,MeasureTheory.measure_singleton]
      apply nz.mono
      intro z hn hz ht
      have hl := pos z hz ht
      change (1 / (1-z))*(ν (Set.Ioi z)).toReal = (Set.Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) z
      rw [tail z hz,max_eq_left (sub_nonneg.mpr hl.le),div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hl)),Set.indicator_of_mem (show z ∈ Set.Ioc (0:ℝ) 1 from ⟨lt_of_le_of_ne hz (Ne.symm hn),hl.le⟩)]
  · intro z
    simp [a,MeasureTheory.Measure.restrict_apply measurableSet_Iic,Set.inter_comm (Set.Iic z),Set.Ioc_inter_Iic,StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal',inf_eq_min,max_comm]

private def loan (z : ℝ) :=
  (1-a.bankLoss) * (∫ v in Set.Icc 0 z, v * a.density v) + z * tailProb z

private def terms (y : Plan) : Prop :=
  let q := y.response.quantity
  let c := y.response.cashQuantity
  let b := y.response.bankThreshold
  let t := y.response.totalThreshold
  let principal := max (1*c-a.cash) 0
  q ≥ 0 ∧ c ≥ 0 ∧ c ≤ q ∧ b ≥ 0 ∧ loan b = principal ∧
  (∀ u, u ≥ 0 ∧ loan u = principal → b ≤ u) ∧
  (principal = 0 → b = 0) ∧
  (∀ r, (∀ u, u ≥ 0 → loan u ≤ r) → principal ≤ r) ∧
  t = b + 1*(q-c) ∧ t ≤ q

private def profit (y : Plan) :=
  (∫ z in Set.Icc y.response.totalThreshold y.response.quantity, tailProb z) -
    min (1*y.response.cashQuantity) a.cash

private theorem offerTerms : terms offer := by
  have h0 : loan 0 = 0 := by simp [loan]
  norm_num [terms, offer, a, h0]
  exact ⟨fun _ h _ => h, fun r h => by simpa [h0] using h 0 le_rfl⟩

-- If either the sales window or the support fits into [u,u+w], this
-- interval's unit indicator dominates the tail on the sales window.
private theorem revenueBound (u v w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : v-u ≤ w ∨ 1 ≤ w) : (∫ z in Set.Icc u v, tailProb z) ≤ w := by
  let g : ℝ → ℝ := fun _ => 1
  have he : (∫ z in Set.Icc u (u+w), g z) = w := by
    simp [g, setIntegral_const, Real.volume_Icc, ENNReal.toReal_ofReal hw]
  refine le_trans ?_ he.le
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have hc : Continuous g := continuous_const
  refine integral_mono_of_nonneg (Filter.eventually_of_forall
    (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg)))
    (hc.integrableOn_Icc.integrable_indicator measurableSet_Icc) ?_
  apply Filter.eventually_of_forall
  intro z
  change (Set.Icc u v).indicator tailProb z ≤ (Set.Icc u (u+w)).indicator g z
  by_cases hz : z ∈ Set.Icc u v
  · rw [Set.indicator_of_mem hz, tail_eq z (hu.trans hz.1)]
    by_cases hb : z ∈ Set.Icc u (u+w)
    · rw [Set.indicator_of_mem hb]
      exact max_le (sub_le_self _ (hu.trans hz.1)) zero_le_one
    · rw [Set.indicator_of_not_mem hb]
      have hl : u+w < z := lt_of_not_ge fun h' => hb ⟨hz.1, h'⟩
      have hv := hz.2
      refine max_le ?_ le_rfl
      rcases h with h|h <;> linarith
  · rw [Set.indicator_of_not_mem hz]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) z

private theorem best (y : Plan) (hy : terms y) : profit offer ≥ profit y := by
  have top : profit offer = 0 := by simp [profit, offer, a]
  rw [top]
  unfold profit
  apply sub_nonpos.mpr
  rcases hy with ⟨_, hn, hc, hb, _, _, _, _, ht, _⟩
  apply le_min
  · exact revenueBound _ _ _ (by linarith) (by linarith) (.inl (by linarith))
  · exact revenueBound _ _ _ (by linarith) zero_le_one (.inr le_rfl)

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 650000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold ()) (b := submitted ()) a offer valid ?_ ?_ (h ())
    · change (a.cost ≤ 1 ∧ (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1) ∧ terms offer ∧ ∀ y, terms y → profit offer ≥ profit y
      exact ⟨⟨by norm_num [a], le_rfl, le_rfl⟩, offerTerms, best⟩
    · rintro ⟨y, hy, hp, _⟩
      dsimp only [gold, WholeReference.model, model, submitted] at hp
      subst y
      have clash := hy.2.2.2.1.2.2.2.2
      norm_num [a, offer] at clash
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
