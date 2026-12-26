import Proof
-- counter 常数需求和实际区间积分，环长 2、站距 8、湾数 1。固定参考未限定窗口只覆盖七份需求副本，提交排除该几何。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open Loop MeasureTheory
namespace RingGap
def d : GInput () := ⟨2,4,0,0,1,1,0,1,0,0,0,0,fun _ _ => 1,
  fun _ _ => True,fun _ x => Continuous x,fun _ _ => True,
  fun a b f => ∫ t in a..b, f t⟩
def x : GPlan () := ⟨1,1,1,1,fun _ => 8,fun _ => 1⟩
theorem accepted : (gold ()).accepts d := by
  norm_num [gold,WholeReference.model,d]
theorem baseEq (s : Bool) (u : ℝ) : base d s u = 1/2 := by
  cases s <;> simp [base,d,intervalIntegral.integral_const]
  all_goals ring
theorem flowEq (s : Bool) (u : ℝ) : flow d x s u = 1/2 := by
  unfold flow
  rw [baseEq]
  simp [x]
theorem top (s : Bool) : peak d x s := by
  refine ⟨0,⟨le_rfl,by norm_num [d]⟩,?_,?_,?_⟩
  · rw [flowEq];norm_num
  · intro i hi;rw [flowEq,flowEq]
  · rw [flowEq];cases s <;>norm_num [x,d]
theorem feasible : (gold ()).feasible d x := by
  refine (goldShape d x).mpr ⟨?_,top true,top false,?_⟩
  · norm_num [rangeOk,d,x,good]
    exact ⟨continuous_const,continuous_const⟩
  · exact ⟨True.intro,True.intro,True.intro,True.intro,True.intro,True.intro⟩
end RingGap
open RingGap
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨⟨y,z⟩,hy,eq,_⟩ := ((h ()).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y = x at eq
  have w : simple d y := hy.2.2.1
  rw [eq] at w
  have bad := (w 0 ⟨le_rfl,by norm_num [d]⟩).1
  norm_num [d,x,low] at bad
end
#print axioms R14result
#check R14result
