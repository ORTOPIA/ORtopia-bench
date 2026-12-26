import Proof
open PipelineInitializationScopes MeasureTheory Pipeline
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace Boundary
-- A submitted kernel is constrained only on physical states, whereas
-- the unrestricted public graph also observes arbitrary negative stock.
abbrev p : GParam := ⟨2,1⟩
def demand : Measure ℝ := (2:ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
def d : GInput p := ⟨1,1,demand,root p⟩
theorem mass (z : ℝ) :
    demand {z} = if z = 0 ∨ z = 1 then (2:ℝ≥0∞)⁻¹ else 0 := by
  by_cases h : z=0
  · subst z
    simp [demand,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply]
  by_cases u : z=1
  · subst z
    simp [demand,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply]
  simp [demand,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply,h,u,Ne.symm h,Ne.symm u]
theorem ok : (WholeReference.model p).accepts d := by
  have prob : IsProbabilityMeasure demand := by
    refine ⟨?_⟩
    simp [demand,Measure.smul_apply,Measure.add_apply,mul_add,ENNReal.inv_two_add_inv_two]
  have nn : ∀ᵐ z ∂demand, 0 ≤ z := by
    apply ae_smul_measure
    rw [ae_add_measure_iff]
    simp [ae_dirac_eq]
  have cube (z : ℝ) : Integrable (fun x : ℝ => x^3) (Measure.dirac z) := by
    apply (integrable_const (μ:=Measure.dirac z) (z^3)).congr
    simp [Filter.EventuallyEq,ae_dirac_eq]
  have atMost (z : ℝ) : demand {z} ≠ 1 := by
    rw [mass]
    split
    · intro h
      have e := ENNReal.inv_two_add_inv_two
      rw [h] at e
      norm_num at e
    · exact zero_ne_one
  refine ⟨⟨by decide,by decide,one_pos,one_pos,prob,nn,?_,atMost,trivial⟩,
     rfl,1,one_pos,?_,?_⟩
  · exact ((cube 0).add_measure (cube 1)).smul_measure (by simp)
  · change demand {0} = _
    simp [mass,one_div]
  · change demand {1} = _
    simp [mass,one_div]
def bad : GPlan p := ⟨fun _ s => if valid s then Measure.dirac 0 else 0⟩
theorem subok : (submitted p).feasible d (bad,table d bad) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    constructor
    · intro s hs
      have he : bad.orders t s = Measure.dirac 0 := if_pos (show valid s from hs)
      rw [he]
      haveI : IsProbabilityMeasure (Measure.dirac (0:ℝ)) := inferInstance
      exact ⟨this,(support _).mpr (by simp [ae_dirac_eq])⟩
    · intro a
      have m : Measurable (fun _ : State p => ((Measure.dirac (0:ℝ)) (Set.Iic a)).toReal) := measurable_const
      have z : Measurable (fun s : State p => if valid s then ((Measure.dirac (0:ℝ)) (Set.Iic a)).toReal else 0) :=
        Measurable.ite good m measurable_const
      convert z using 1
      funext s
      by_cases hv : valid s
      · simp only [bad,if_pos hv,if_pos (show s.1 ≥ 0 ∧ ∀ i,s.2 i ≥ 0 from hv)]
        rfl
      · simp only [bad,if_neg hv,if_neg (show ¬ (s.1 ≥ 0 ∧ ∀ i,s.2 i ≥ 0) from hv)]
  · exact fun s _ => terminal d bad s
  · exact fun t s _ => recur d bad t s
  · exact fun t ht s _ => runout d bad t ht s

theorem originalGraphsDiffer :
    ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a := WholeReference.model p) (b := submitted p) d
    (bad,table d bad) ok subok ?_ (hall p)
  rintro ⟨y,h,e,_⟩
  change y = bad at e
  subst y
  have hp := ((h 0).2 (-1,fun _ => 0)).1
  have hu := hp.measure_univ
  norm_num [bad,valid] at hu
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
