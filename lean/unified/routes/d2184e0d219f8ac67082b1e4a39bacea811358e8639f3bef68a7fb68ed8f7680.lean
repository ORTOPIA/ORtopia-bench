import Proof
-- counter 公开的 almostSureAt 不要求向上封闭，构造只接受严格子事件而拒绝全集的运算，提交可行而参考无解。该运算不是真实概率。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace FuelWitness
abbrev q : GParam := ⟨Bool,1⟩
def d : GInput q :=
  ⟨1,0,1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,
    fun w _ => if w = true then 1 else 2,fun _ _ => 0,fun f => f true,fun _ _ f => f true,
    fun _ _ e => e true ∧ ¬e false,fun z f n => Nat.rec z f n,fun _ => True⟩
def x : GPlan q := ⟨fun _ _ _ => 0⟩
theorem accepted : (gold q).accepts d := by
  refine ⟨⟨by decide,zero_le_one,le_rfl,zero_le_one,le_rfl,le_rfl⟩,?_,fun _ => ⟨rfl,fun _ => rfl⟩,?_,?_⟩
  · exact fun _ => ⟨⟨le_rfl,le_rfl⟩,rfl⟩
  · exact fun _ _ => ⟨le_rfl,le_rfl⟩
  · norm_num [d]
theorem feasible : (submitted q).feasible d x := by
  constructor
  · intro i hi
    exact True.intro
  · intro i hi
    change i+1 < 1 at hi
    omega
theorem none (y : GPlan q) (hy : (gold q).feasible d y) : False := by
  apply hy.2.2.2
  intro i
  have he : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  rw [he]
  exact ⟨le_rfl,zero_le_one⟩
end FuelWitness
open FuelWitness
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_,_⟩ := ((h q).2 d accepted _ _).mpr ⟨x,feasible,rfl,rfl⟩
  exact none y hy
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (submitted p).feasible d x) ∧ ¬ (∃ y, (gold p).feasible d y) := by
  refine ⟨q,d,accepted,True.intro,⟨x,feasible⟩,?_⟩
  rintro ⟨y,hy⟩
  exact FuelWitness.none y hy
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
