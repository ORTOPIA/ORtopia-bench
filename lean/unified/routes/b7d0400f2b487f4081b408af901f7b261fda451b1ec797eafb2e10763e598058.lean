import Proof
-- counter 公开参数 powReal 允许把 0 的正数次幂设成 1。目标值 1 与 0 不同。采用正常实幂时该例无效。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace DiscountWitness
abbrev q : GParam := ⟨Unit,Unit,1,1⟩
def d : GInput q :=
  ⟨(),1,0,0,fun _ _ => False,fun _ => 1,fun _ _ => True,fun _ _ => True,
    fun _ _ => 0,fun _ _ _ _ => (),fun _ f n => Nat.rec () f n,fun _ _ => 1,
    fun f => f 0,fun f => f ()⟩
def x : GPlan q := ⟨fun _ _ _ => 0⟩
theorem accepted : (gold q).accepts d := by
  refine ⟨⟨zero_le_one,le_rfl,zero_lt_one⟩,fun _ => zero_le_one,fun _ => ⟨rfl,fun _ => rfl⟩,?_⟩
  exact fun _ _ _ h => h.1.elim
theorem feasible : (gold q).feasible d x := by
  simp [gold,WholeReference.model,d,x]
theorem eqA : (gold q).value d x = 1 := by
  dsimp only [gold,WholeReference.model,d,x]
  norm_num
theorem eqB (y : GPlan q) : (submitted q).value d y = 0 := by
  dsimp only [submitted,d]
  norm_num
end DiscountWitness
open DiscountWitness
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,_,_,hv⟩ := ((h q).2 d accepted _ 1).mp ⟨x,feasible,rfl,eqA⟩
  exact zero_ne_one ((eqB y).symm.trans hv)
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (gold p).feasible d x ∧ 1 ≤ (gold p).value d x) ∧
      ¬ (∃ x, (submitted p).feasible d x ∧ 1 ≤ (submitted p).value d x) := by
  refine ⟨q,d,accepted,True.intro,⟨x,feasible,eqA.ge⟩,?_⟩
  rintro ⟨y,_,hy⟩
  exact (not_le.mpr (zero_lt_one : (0:ℝ)<1)) (hy.trans (eqB y).le)
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
