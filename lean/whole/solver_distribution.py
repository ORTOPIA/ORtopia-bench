"""Compare a global budget to the budget on each observable event.

Use a half-mass atom in each of two market histories. A third outcome
of mass zero separates raw demand from its observed conditional mean.
The unconditional payment exactly meets the budget. On the high-demand
event, the payment exceeds the event's share of the budget.
"""


IMPORTS = ("Mathlib.MeasureTheory.Integral.SetIntegral", "Mathlib.Tactic.NormNum",
           "Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x" and "∫" in rows and "∀" in rows
            and all(t in reference for t in ("MeasurableSpace.comap", "def history",
                "def ordered", "def payment", "IsProbabilityMeasure", "@MeasurableSet",
                "d.market", "d.finish", "d.budget", "¬@Measurable")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("missing conditional payment signature")
    return _BUDGET


# The two-atom law adapts the analytic admission example in field_trials_analytic.
# The observation and budget witness are checked against both original models.
_BUDGET = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open WholeReference MeasureTheory
private abbrev p0 : GParam := ⟨Fin 3, ⊤⟩
private def signal : Fin 3 → ℝ := fun w => if w.val = 1 then 1 else 0
private def atomicLaw := ((1:ENNReal)/2) • Measure.dirac (0:Fin 3) + ((1:ENNReal)/2) • Measure.dirac (1:Fin 3)
private def a : GInput p0 :=
  ⟨atomicLaw, fun _ => signal, fun w => (w.val:ℝ), fun _ => 0, fun _ => signal, 2, 1, 1/16, 1⟩
private def offer : GPlan p0 := ⟨fun _ => 1/2, 0⟩

private theorem admissible : (gold p0).accepts a := by
  let f : Fin 3 → ℝ := fun w => if w.val=1 then 1 else 0
  let g : Fin 3 → ℝ := fun w => (w.val:ℝ)
  let μ := ((1:ENNReal)/2) • Measure.dirac (0:Fin 3) + ((1:ENNReal)/2) • Measure.dirac (1:Fin 3)
  have prob : IsProbabilityMeasure μ := by
    constructor
    simpa [μ,Measure.add_apply,Measure.smul_apply] using ENNReal.add_halves (1:ENNReal)
  have integrable : ∀ F : Fin 3 → ℝ, Integrable F μ := by
    intro F
    have h : ∀ v : Fin 3, Integrable F (Measure.dirac v) := by
      intro v
      apply (integrable_const (μ:=Measure.dirac v) (F v)).congr
      simp [ae_dirac_eq,Filter.EventuallyEq]
    exact ((h 0).smul_measure (by simp)).add_measure ((h 1).smul_measure (by simp))
  have agree : f =ᶠ[ae μ] g := by
    refine ae_add_measure_iff.mpr ⟨ae_smul_measure ?_ _,ae_smul_measure ?_ _⟩
    all_goals simp [ae_dirac_eq,f,g]
  have hist : ∀ t : ℝ, 0≤t → history a t = MeasurableSpace.comap f inferInstance := by
    intro t ht
    apply le_antisymm
    · exact iSup_le fun _ => le_rfl
    · exact le_iSup (fun s : {s : ℝ // 0 ≤ s ∧ s ≤ t} => MeasurableSpace.comap (a.market s.val) inferInstance) ⟨0,le_rfl,ht⟩
  refine ⟨prob,by norm_num [a],by norm_num [a],by norm_num [a],by norm_num [a],?_,?_,integrable g,?_,?_,?_,?_⟩
  · intro w
    exact Nat.cast_nonneg _
  · exact fun _ _ => trivial
  · rw [hist _ (by norm_num [a])]
    intro h
    have ex := h (show MeasurableSet (Set.Ici (2:ℝ)) from measurableSet_Ici)
    obtain ⟨b,hb,he⟩ := ex
    have equiv := Set.ext_iff.mp he
    have hh := (equiv (2:Fin 3)).mpr (show g 2 ∈ Set.Ici (2:ℝ) by norm_num [g])
    have hn := (equiv (0:Fin 3)).mp (show f 0 ∈ b from hh)
    change g 0 ∈ Set.Ici (2:ℝ) at hn
    norm_num [g] at hn
  · intro t ht _
    rw [hist t ht]
    refine ⟨Measurable.of_comap_le le_rfl,integrable f,?_,?_,fun _ _ => trivial,integrable f⟩
    · intro w
      change 0 ≤ f w
      simp only [f]
      split <;> norm_num
    · intro S _
      exact integral_congr_ae (ae_restrict_of_ae agree)
  · exact fun _ _ _ _ _ => ⟨le_rfl,fun _ _ => rfl⟩
  · intro indep
    let S := f ⁻¹' Set.Ici (1:ℝ)
    have hs : @MeasurableSet _ (history a a.finish) S := by
      rw [hist _ (by norm_num [a])]
      exact ⟨Set.Ici (1:ℝ),measurableSet_Ici,rfl⟩
    have he := indep S hs (Set.Ici 1) measurableSet_Ici
    change μ (S ∩ g ⁻¹' Set.Ici (1:ℝ)) = μ S * μ (g ⁻¹' Set.Ici (1:ℝ)) at he
    have hh := congrArg ENNReal.toReal he
    norm_num [μ,S,f,g,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator,ENNReal.toReal_mul,ENNReal.toReal_inv] at hh

private theorem average (F : Fin 3 → ℝ) :
    (∫ w, F w ∂atomicLaw) = (1/2)*F 0 + (1/2)*F 1 := by
  have h : ∀ v : Fin 3, Integrable F (((1:ENNReal)/2) • Measure.dirac v) := by
    intro v
    apply Integrable.smul_measure _ (by simp)
    apply (integrable_const (μ:=Measure.dirac v) (F v)).congr
    simp [ae_dirac_eq,Filter.EventuallyEq]
  unfold atomicLaw
  rw [integral_add_measure (h 0) (h 1)]
  norm_num [integral_smul_measure,integral_dirac,ENNReal.toReal_inv]

private theorem history0 : history a 0 = MeasurableSpace.comap signal inferInstance := by
  apply le_antisymm
  · exact iSup_le fun _ => le_rfl
  · exact le_iSup (fun s : {s : ℝ // 0 ≤ s ∧ s ≤ 0} => MeasurableSpace.comap (a.market s.val) inferInstance) ⟨0,le_rfl,le_rfl⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1200000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold p0) (b := submitted p0) a offer admissible ?_ ?_ (h p0)
    · dsimp only [submitted,a,offer,p0]
      norm_num [average,signal]
    · rintro ⟨y,hy,hp,_⟩
      dsimp only [gold,WholeReference.model,submitted] at hp
      subst y
      let S := signal ⁻¹' Set.Ici (1:ℝ)
      have hs : @MeasurableSet _ (history a 0) S := by
        rw [history0]
        exact ⟨Set.Ici (1:ℝ),measurableSet_Ici,rfl⟩
      have ev := hy.2.2.2.2.2 S hs
      have he : MeasurableSet S := trivial
      rw [← integral_indicator he, ← integral_indicator he] at ev
      norm_num [payment,ordered,offer,a,S,average,Set.indicator,signal] at ev
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
