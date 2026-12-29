import Source
import Cost
open MeasureTheory In490 WholeReference
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Paths490

theorem smallMass : (1/2:ℝ≥0∞) < 1 := by
  have h : ENNReal.ofReal ((1:ℝ)/2) < ENNReal.ofReal 1 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr (by norm_num)
  rwa [half,ENNReal.ofReal_one] at h

/-- This witness satisfies all input expressions separately emitted by
    the accepted manuscript, including its derived initial-state condition. -/
theorem allClauses : sourceInput490 params concrete := by
  refine ⟨by decide, by norm_num [concrete], ⟨concreteImage.1.1.2.2.2.2.1,?_,?_,?_⟩,
    ?_,⟨⟨rfl,⟨(1:ℝ),zero_lt_one,?_,?_⟩⟩,?_⟩,?_,?_,?_⟩
  · norm_num [fair]
    simpa using ENNReal.add_halves (1:ℝ≥0∞)
  · intro z hz
    by_cases h : 0 = z
    · subst z
      norm_num [fair,smallMass]
    by_cases h' : 1 = z
    · subst z
      norm_num [fair,smallMass]
    norm_num [fair,h,h']
  · norm_num [fair]
  · norm_num [concrete,params]
  · norm_num [fair,half]
  · norm_num [fair,half]
  · intro tb ht
    simp only [Set.mem_setOf_eq] at ht
    rcases ht with ⟨h,a|a|a⟩|⟨h,a|a|a|a⟩|⟨h,a|a|a⟩ <;> norm_num [h,a]
  · intro _
    norm_num [concrete,params]
  · intro _
    norm_num [concrete,params,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac]
  · intro j hj
    change 3 ≤ j.val.succ at hj
    change 1 ≤ j.val
    omega

theorem exactSourceRefutation :
    ¬ (∀ p : Parameter, ∀ d : Input p, sourceInput490 p d →
      (model p).accepts d → atInput d) :=
  fun h => everyOriginal concrete concreteImage
    (h params concrete allClauses concreteImage.1)

theorem concreteDifference :
    sourceInput490 params concrete ∧ originalInput concrete ∧
    PlanGraph.Reachable (model params) concrete (ones params) 3 ∧
    (∀ v, ¬ PlanGraph.Reachable (submitted params) concrete (ones params) v) ∧
    PlanGraph.Reachable (model params) concrete (normalized (ones params)) 3 :=
  ⟨allClauses,concreteImage,⟨ones params,referenceOnes concrete,rfl,concreteCost⟩,
    excluded concrete (by decide),
    ⟨normalized (ones params),(normalizedOnes concrete).1,rfl,concreteNormalizedCost⟩⟩

end Paths490
#print axioms Paths490.allClauses
#print axioms Paths490.exactSourceRefutation
#print axioms Paths490.concreteDifference
