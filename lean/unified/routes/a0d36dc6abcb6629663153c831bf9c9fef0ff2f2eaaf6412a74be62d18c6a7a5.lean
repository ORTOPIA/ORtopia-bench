import Proof
-- counter 公开 terminal 可恒为 2，flow 恒零，不满足年金分拆。参考可行，提交附加上界失败。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace ContractWitness
abbrev q : GParam := ⟨Unit,Unit,Unit⟩
def d : GInput q := ⟨True,fun _ => True,1,1,0,0,1,2,1,2,fun _ _ => True,fun _ => True,
  fun _ => True,fun _ => True,fun _ => True,fun _ => True,fun _ _ _ _ => (),
  fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ _ => 2,fun _ _ _ _ => 0,
  fun _ e => e ()⟩
def x : GPlan q := ⟨fun _ => 0,fun _ => 0,()⟩
theorem accepted : (gold q).accepts d := by
  norm_num [gold,WholeReference.model,d]
theorem feasible : (gold q).feasible d x := by
  refine ⟨⟨True.intro,True.intro,True.intro⟩,⟨True.intro,True.intro,True.intro⟩,
    fun _ => ⟨le_rfl,le_rfl,zero_le_one,fun _ _ => le_rfl⟩,?_,fun _ => le_rfl⟩
  intro i h z
  simp [d]
theorem impossible (y : GPlan q) (hy : (submitted q).feasible d y) : False := by
  simp only [submitted,and_assoc] at hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bad⟩ := hy
  have t := bad True (fun _ => True) True.intro
  norm_num [d] at t
end ContractWitness
open ContractWitness
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  exact impossible y hy
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (gold p).feasible d x) ∧ ¬ (∃ y, (submitted p).feasible d y) := by
  refine ⟨q,d,accepted,True.intro,⟨x,feasible⟩,?_⟩
  rintro ⟨y,hy⟩
  exact impossible y hy
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
