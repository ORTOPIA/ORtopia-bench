import Proof
-- counter 零库存之外，参考只约束实际到访的报价，公开提交要求全部历史可行。离轨报价 2 超出 [0,1]，不影响实际策略价值。另证公开输入允许零测路径初态失配，提交要求逐路径初态相符故无解；按实际库存从同一初态递推时该例排除。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace OffPath
abbrev q : GParam := ⟨1,Bool,Unit⟩
def d : GInput q := ⟨0,1,0,0,0,fun _ => 0,fun _ _ => 0,false,fun _ _ _ _ => false,
    fun _ _ _ _ => 0,fun _ _ _ _ => false,fun _ _ f => f (),fun _ _ e => e ()⟩
def x : GPlan q := ⟨fun w => if w = true then 2 else 0,fun _ => 0⟩
theorem accepted : (gold q).accepts d := ⟨by decide,le_rfl,zero_lt_one⟩
theorem feasible : (gold q).feasible d x := by
  refine ⟨rfl,rfl,?_⟩
  intro t
  simp [d,x]
end OffPath
open OffPath
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,eq,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y = x at eq
  have u := (hy.1 true).2
  rw [eq] at u
  norm_num [x,d] at u
namespace NullTrajectory
abbrev r : GParam := ⟨1,Bool,Bool⟩
-- Both probability operations evaluate at false (a point mass). The history and
-- stock at true are off the support. Only the input language allows these versions.
def arr : GInput r := ⟨0,1,0,0,0,fun _ => 0,fun _ _ => 0,false,fun _ _ _ _ => false,
  fun _ _ w _ => if w = true then 1 else 0,
  fun _ _ _ _ => false,fun _ _ f => f false,fun _ _ e => e false⟩
def idle : GPlan r := ⟨fun _ => 0,fun _ => 0⟩
theorem existsA : (gold r).feasible arr idle := by
  refine ⟨rfl,rfl,?_⟩
  intro t
  norm_num [arr,idle]
end NullTrajectory
open NullTrajectory
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (gold p).feasible d x) ∧ ¬ (∃ y, (submitted p).feasible d y) := by
  refine ⟨r,arr,⟨by decide,le_rfl,zero_lt_one⟩,True.intro,⟨_,existsA⟩,?_⟩
  rintro ⟨y,hy⟩
  have bad := (hy.2.1 true).1
  norm_num [arr] at bad
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
