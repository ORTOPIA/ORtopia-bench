import Proof
-- counter 公开 pre 可把工作量恒置 0，未要求严格前缀。单次到达后的工作量为 1，提交额外要求等于前值。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace WaitingGap
abbrev q : GParam := ⟨Bool,Unit⟩
def d : GInput q := ⟨1,1,fun u => u - u^2/2,fun x => 1-x,fun x => 1-x,fun x => x,
  false,fun _ _ => false,fun _ _ => 0,fun _ => True,fun _ => True,
  fun b f => if b = true then f false else 0,fun _ _ => 0,fun _ f => f (),fun f => f 1⟩
def x : GPlan q := ⟨fun _ => 0,fun b => if b = true then 1 else 0⟩
theorem accepted : (gold q).accepts d := by
  refine ⟨?_,?_,?_⟩
  · norm_num [d]
  · intro y h
    change 0 ≤ y ∧ y ≤ 1 at h
    dsimp only [d]
    constructor
    · nlinarith [h.1,h.2]
    · exact ⟨by linarith [h.2],by linarith [h.1],by ring⟩
  · intro y h
    dsimp only [d] at h ⊢
    exact ⟨by linarith [h.2],by linarith [h.1],by ring⟩
theorem feasible : (gold q).feasible d x := by
  refine ⟨⟨True.intro,True.intro,rfl⟩,?_,?_⟩
  · intro i
    cases i <;> norm_num [d,x]
  · intro i
    cases i <;> norm_num [d,x]
end WaitingGap
open WaitingGap
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,eq,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y = x at eq
  have e := (hy.2.2.1 true).1
  rw [eq] at e
  exact one_ne_zero e
def observed : GInput q := {d with point := fun _ _ => true}
def halfPrice : GPlan q := ⟨fun _ => 1/2,fun b => if b = true then 1/2 else 0⟩
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (gold p).feasible d x ∧ 1/4 ≤ (gold p).value d x) ∧
      ¬ (∃ y, (submitted p).feasible d y ∧ 1/4 ≤ (submitted p).value d y) := by
  refine ⟨q,observed,accepted,True.intro,⟨halfPrice,?_,?_⟩,?_⟩
  · refine ⟨⟨True.intro,True.intro,rfl⟩,?_,?_⟩
    · intro i
      cases i <;> norm_num [observed,d,halfPrice]
    · intro i
      cases i <;> norm_num [observed,d,halfPrice]
  · dsimp only [gold,WholeReference.model]
    norm_num [observed,d,halfPrice]
  · rintro ⟨y,hy,hv⟩
    obtain ⟨hw,hs⟩ := hy.2.2.1 true
    dsimp only [submitted] at hv
    norm_num [observed,d] at hv
    norm_num [observed,d] at hs hw
    rw [hw] at hs
    split_ifs at hs hv <;> nlinarith
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
