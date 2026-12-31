import Submission
import PlanGraph
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.NormNum
open AdaptedBookingScopes MeasureTheory Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
abbrev size : Parameter := ⟨1,1,1,1⟩
def zeroData : Input size := ⟨Measure.dirac 0,fun _ _ => 1,fun _ => 0⟩
def acceptOffPath : Rule size :=
  ⟨fun _ w => if w 0 0 = 1 then some 0 else none⟩
theorem cdfOne (t : K size) (j : J size) (z : ℝ) (hz : 0 ≤ z) :
    (zeroData.law {w | w t j ≤ z}).toReal = 1 := by
  rw [show zeroData.law = Measure.dirac 0 from rfl, Measure.dirac_apply_of_mem
     (show (0:AdaptedBookingScopes.Path size) ∈ {w | w t j ≤ z} from hz)]
  simp
theorem accepted : (WholeReference.model size).accepts zeroData := by
  refine ⟨⟨⟨le_rfl,?_,fun _ => le_rfl,fun _ => ⟨1,fun _ => Or.inr rfl⟩,?_,?_⟩,?_,trivial⟩,by decide,by decide⟩
  · change IsProbabilityMeasure (Measure.dirac (0 : AdaptedBookingScopes.Path size))
    infer_instance
  · intro t
    constructor
    · simp [zeroData,ae_iff,Measure.dirac_apply]
    · intro j
      constructor
      · haveI : IsProbabilityMeasure zeroData.law := by
          change IsProbabilityMeasure (Measure.dirac (0 : AdaptedBookingScopes.Path size))
          infer_instance
        apply (integrable_const (0:ℝ)).congr
        rw [show zeroData.law = Measure.dirac 0 from rfl]
        change ∀ᵐ w ∂Measure.dirac (0:AdaptedBookingScopes.Path size), (0:ℝ) = w t j
        simp [ae_iff,Measure.dirac_apply]
      · exact (continuousOn_const (c:=(1:ℝ))).congr (fun z hz => cdfOne t j z (le_of_lt hz))
  · intro h _
    simp [K,size,Fin.forall_fin_one]
  · refine ⟨by decide,fun _ => ⟨0,by simp [zeroData]⟩,?_⟩
    intro t j
    refine ⟨1,one_pos,?_⟩
    intro z hz
    change (zeroData.law {w | w t j ≤ z}).toReal = (zeroData.law {w | w t j ≤ 0}).toReal +
      (1-(zeroData.law {w | w t j ≤ 0}).toReal)*min 1 (z/1)
    rw [cdfOne t j z hz,cdfOne t j 0 le_rfl]
    simp
theorem good : (WholeReference.model size).feasible zeroData acceptOffPath := by
  constructor
  · intro t
    let see : AdaptedBookingScopes.Path size → AdaptedBookingScopes.Path size := fun w k j =>
      if t.val ≤ k.val ∧ k.val < size.knownPeriods then w k j else 0
    change @Measurable _ _ (MeasurableSpace.comap see inferInstance) ⊤ (acceptOffPath.accept t)
    have hs : see = id := by
      funext w k j
      have eq : t.val = k.val := congrArg Fin.val (Subsingleton.elim t k)
      simp [see,eq,k.isLt]
    rw [hs,MeasurableSpace.comap_id]
    have hm : Measurable (fun w : AdaptedBookingScopes.Path size => w 0 0) :=
      (measurable_pi_apply (0 : J size)).comp (measurable_pi_apply (0 : K size))
    exact Measurable.ite (hm (measurableSet_singleton (1:ℝ))) measurable_const measurable_const
  · rw [show zeroData.law = Measure.dirac 0 from rfl,ae_iff,Measure.dirac_apply,indicator_of_not_mem]
    · simp only [mem_setOf_eq,not_not]
      intro i
      have rule (t : T size) : acceptOffPath.accept t 0 = none := by simp [acceptOffPath]
      simp only [rule]
      change (∑ _ : T size, ((0:Nat):ℝ)) ≤ 0 ∧ ∀ t : T size, ((0:Nat):ℝ) ≤
        0 - ∑ u : T size, if t.val < u.val then ((0:Nat):ℝ) else 0
      simp
theorem strictDifferent : ¬ ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro h
  obtain ⟨x,hx,hp,_⟩ := ((h size).2 zeroData accepted acceptOffPath _).mp ⟨acceptOffPath,good,rfl,rfl⟩
  change x.1 = acceptOffPath at hp
  let w : AdaptedBookingScopes.Path size := fun _ _ => 1
  have ha := hx.2.2.2.2.2.1 w (fun k => ⟨fun _ => zero_le_one,fun _ _ _ => Subsingleton.elim _ _⟩) 0 0
  have hi := hx.2.2.2.1 w
  rw [hp] at ha
  have eq : (x.2.2 (Nat.succ ((0:T size).val)) w) 0 = 0 := congrFun hi 0
  have hh := ha.2.1
  rw [ha.1,eq] at hh
  norm_num [zeroData,acceptOffPath,w,J,size] at hh
#print axioms strictDifferent
