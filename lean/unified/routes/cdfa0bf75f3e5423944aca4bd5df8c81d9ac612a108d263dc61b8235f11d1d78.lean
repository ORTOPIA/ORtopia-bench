import Proof
-- counter 公开输入允许抽样恰等门槛且有原子质量，提交用 ≤ 而参考用 <，逐路径图不同。连续均匀抽样时不据此否定期望值等价。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace SeasonBoundary
abbrev q : GParam := ⟨1,1,Unit,Unit⟩
def d : GInput q := ⟨1,1,2,0,-2,-1,1,-3,-1,fun _ => 1/2,
    fun _ _ => 1/2,fun _ _ _ => (),fun f => f (),fun e => e ()⟩
def x : GPlan q := ⟨fun _ => 1,fun _ _ => 1,fun _ _ => False,fun _ _ => 1⟩
theorem accepted : (gold q).accepts d := by
  norm_num [gold,WholeReference.model,d,q]
theorem feasible : (gold q).feasible d x := by
  refine ⟨fun _ => ⟨le_rfl,by norm_num [d,x]⟩,fun _ _ _ => rfl,?_⟩
  intro season
  refine ⟨rfl,?_⟩
  intro t
  simp [d,x]
end SeasonBoundary
open SeasonBoundary
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,eq,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y = x at eq
  have u := hy.2.2.2.1 () 0 ⟨0,by decide⟩
  rw [eq] at u
  exact u.mpr ⟨by decide,le_rfl⟩
def withSale : GPlan q := ⟨fun _ => 1,fun _ _ => 1,fun _ _ => True,fun _ _ => 1⟩
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ y, (submitted p).feasible d y ∧ 1 ≤ (submitted p).value d y) ∧
      ¬ (∃ y, (gold p).feasible d y ∧ 1 ≤ (gold p).value d y) := by
  refine ⟨q,d,accepted,True.intro,⟨withSale,?_,?_⟩,?_⟩
  · refine ⟨fun _ => ⟨le_rfl,by norm_num [d,withSale]⟩,fun _ => rfl,fun _ _ _ => rfl,
      fun _ _ _ => ⟨fun _ => ⟨by change (1:ℕ)>0; decide,le_rfl⟩,fun _ => True.intro⟩,?_⟩
    intro _ _ t
    have h : t.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt)
    simp [d,withSale,h]
  · dsimp only [submitted]
    norm_num [d,withSale,q,Fin.sum_univ_one]
  · rintro ⟨y,hy,hv⟩
    have b : ¬ y.sold () 0 := by
      intro h
      have z := (((hy.2.2 ⟨0,by decide⟩).2 ⟨0,by decide⟩).1.mp h).2
      exact lt_irrefl _ z
    dsimp only [gold,WholeReference.model] at hv
    norm_num [d,q,Fin.sum_univ_one,b] at hv
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
