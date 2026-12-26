import Proof
-- counter 公开参考未限制多等级叠加后的最坏道路能力非负。构造名义 1 两级降为 0 的道路，可行域差异来自题面明定的道路约束。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open CompleteReliefEpigraph
open scoped BigOperators
namespace Emergency
abbrev q : GParam := ⟨2,1,2,1⟩
def z : Support := ⟨0,0,0⟩
def d : GInput q := ⟨fun _ => ⟨0,by decide⟩,fun _ => ⟨1,by decide⟩,fun _ => 0,fun _ => 1,
  fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ _ => 0,
  fun _ => 1,fun _ => 0,fun _ => 0,fun _ _ _ => z,fun _ _ _ => z,fun _ _ => z,
  fun _ _ => 0,fun _ _ => z⟩
def x : GPlan q := ⟨fun _ => false,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
  fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,0⟩
theorem accepted : (gold q).accepts d := by
  change supportOK d
  norm_num [supportOK,d,z,supported,roadLower,q,List.finRange]
theorem feasible : (gold q).feasible d x := by
  refine ⟨fun _ _ => le_rfl,?_,?_⟩
  · intro i
    simp [x,bit]
  intro v h
  have h₁ (e : E q) : v.origin e = 0 := le_antisymm (h.2.2 e).1 ((h.2.2 e).2.2 (by decide)).1
  have h₂ (e : E q) : v.destination e = 0 := le_antisymm (h.2.2 e).2.1 ((h.2.2 e).2.2 (by decide)).2
  simp [inner,d,x,h₁,h₂,endpoint,z]
theorem impossible (y : GPlan q) (hy : (submitted q).feasible d y) : False := by
  have h : Aid.roadOK d := hy.2.1
  have z0 := h ⟨0,by decide⟩
  norm_num [d,z,q,Fin.sum_univ_two] at z0
end Emergency
open Emergency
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
