import Paths
import Mathlib.Tactic.Positivity

namespace Paths490
open MeasureTheory PipelineInitializationScopes
open In490 (ones)
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 5000
set_option linter.unusedVariables false
noncomputable section

abbrev params : Parameter := ⟨3,1⟩
def concrete : Input params :=
  ⟨1,1,(1/2 : ℝ≥0∞) • Measure.dirac (0:ℝ) + (1/2 : ℝ≥0∞) • Measure.dirac (1:ℝ),
   (0,fun _ => 0)⟩


theorem half : ENNReal.ofReal ((1:ℝ)/2) = 1/2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

theorem fair (f : ℝ → ℝ≥0∞) :
    (∫⁻ z, f z ∂concrete.demand) = (1/2) * f 0 + (1/2) * f 1 := by
  simp only [concrete,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac]

theorem step (n t : ℕ) (s : State params) :
    expected concrete (ones params) (n+1) t s =
      (1/2) * (periodCost concrete s t 0 + expected concrete (ones params) n (t+1)
        (next s (if t < 3 then 1 else 0) 0)) +
      (1/2) * (periodCost concrete s t 1 + expected concrete (ones params) n (t+1)
        (next s (if t < 3 then 1 else 0) 1)) := by
  rw [expected]
  by_cases h : t < 3
  · rw [dif_pos (show t < params.horizon from h),if_pos h]
    simp only [ones,lintegral_dirac,fair]
  · rw [dif_neg (show ¬ t < params.horizon from h),if_neg h]
    exact fair _

def slot (s : ℝ) : State params := (s,fun _ => 1)
theorem cost0 (t : ℕ) (ht : 1 ≤ t) (s : ℝ) (hs : 0 ≤ s) :
    periodCost concrete (slot s) t 0 = ENNReal.ofReal (s+1) := by
  have hp : 0 ≤ s + 1 := by linarith
  simp [periodCost,net,concrete,params,slot,not_lt.mpr ht,max_eq_left hp,
    max_eq_right (neg_nonpos.mpr hp), max_eq_right (by linarith : -1 + -s ≤ 0)]

theorem cost1 (t : ℕ) (ht : 1 ≤ t) (s : ℝ) (hs : 0 ≤ s) :
    periodCost concrete (slot s) t 1 = ENNReal.ofReal s := by
  simp [periodCost,net,concrete,params,slot,not_lt.mpr ht,max_eq_left hs,
    max_eq_right (neg_nonpos.mpr hs)]

theorem next0 (s : ℝ) (hs : 0 ≤ s) : next (slot s) 1 0 = slot (s+1) := by
  have hp : 0 ≤ s + 1 := by linarith
  simp [next,net,slot,params,max_eq_left hp]
theorem next1 (s : ℝ) (hs : 0 ≤ s) : next (slot s) 1 1 = slot s := by
  simp [next,net,slot,params,max_eq_left hs]

theorem avg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1/2)*ENNReal.ofReal x + (1/2)*ENNReal.ofReal y = ENNReal.ofReal ((x+y)/2) := by
  rw [← half,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem d4 (s : ℝ) (hs : 0 ≤ s) :
    expected concrete (ones params) 1 3 (slot s) = ENNReal.ofReal (s+1/2) := by
  rw [step 0, cost0 3 (by decide) s hs,cost1 3 (by decide) s hs]
  simp only [expected,add_zero]
  rw [avg _ _ (by positivity) hs]
  congr 1
  ring

theorem d3 (s : ℝ) (hs : 0 ≤ s) :
    expected concrete (ones params) 2 2 (slot s) = ENNReal.ofReal (2*s+3/2) := by
  rw [step 1,cost0 2 (by decide) s hs,cost1 2 (by decide) s hs,if_pos (by decide : 2<3),
    next0 s hs,next1 s hs,d4 _ (by positivity),d4 _ hs,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),avg _ _ (by positivity) (by positivity)]
  congr 1
  ring

theorem d2 (s : ℝ) (hs : 0 ≤ s) :
    expected concrete (ones params) 3 1 (slot s) = ENNReal.ofReal (3*s+3) := by
  rw [step 2,cost0 1 (by decide) s hs,cost1 1 (by decide) s hs,if_pos (by decide : 1<3),
    next0 s hs,next1 s hs,d3 _ (by positivity),d3 _ hs,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),avg _ _ (by positivity) (by positivity)]
  congr 1
  ring

theorem concreteImage : In490.originalInput concrete := by
  obtain ⟨⟨T,L⟩,⟨a,b,m,st⟩,ht,hl,ha,hb,hm,⟨had,hz⟩,_⟩ := actualData
  change T = 3 at ht
  change L = 1 at hl
  change a = 1 at ha
  change b = 1 at hb
  change m = _ at hm
  change st = _ at hz
  subst T L a b m st
  exact ⟨had,rfl⟩

theorem concreteCost : (WholeReference.model params).value concrete (ones params) = 3 := by
  rw [actualValue,step 3,if_pos (by decide : 0<3)]
  have h0 : next (p:=params) (0,fun _ => 0) 1 0 = slot 0 := by simp [slot,next,net,params]
  have h1 : next (p:=params) (0,fun _ => 0) 1 1 = slot 0 := by norm_num [slot,next,net,params]
  have hcost (z : ℝ) : periodCost concrete (0,fun _ => 0) 0 z = 0 := by
    simp [periodCost,params]
  rw [h0,h1,hcost,hcost,zero_add,zero_add,d2 0 le_rfl,avg _ _ (by norm_num) (by norm_num)]
  norm_num

theorem concreteNormalizedCost :
    (WholeReference.model params).value concrete (normalized (ones params)) = 3 :=
  (normalizedOnes concrete).2.symm.trans concreteCost

end
end Paths490
#print axioms Paths490.concreteImage
#print axioms Paths490.concreteCost
#print axioms Paths490.concreteNormalizedCost
