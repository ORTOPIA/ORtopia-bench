import Proof
-- counter 公开域允许初始期望人数 3/2，常值轨迹可行，提交要求正整数故无解。题面业务采用正整数时不构成业务反例。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace RankWitness
abbrev q : GParam := ⟨ℝ,1⟩
def d : GInput q :=
  ⟨0,1,1,fun _ => 1,fun _ => 3/2,fun _ => 3/2,
   fun _ _ => 1,fun _ _ => 1,fun _ _ => 0,fun _ => True,fun f => f 0,
   fun _ _ _ _ => 2/3,fun _ _ _ _ => 0⟩
def x : GPlan q :=
  ⟨fun _ => 1,fun _ _ => 1,fun _ _ => 3/2,fun _ _ => 3/2⟩
theorem accepted : (gold q).accepts d := by
  norm_num [gold,WholeReference.model,d,q]
theorem admissible : (gold q).feasible d x := by
  dsimp only [gold,WholeReference.model,d,q,x]
  norm_num
theorem impossible (y : GPlan q) (h : (submitted q).feasible d y) : False := by
  obtain ⟨a,b⟩ := (RankCost.convert d accepted y).mpr h
  let i : Fin q.nZone := ⟨0,by decide⟩
  have init := (a.1 i).1
  obtain ⟨n,e⟩ := (b d.start i).1
  rw [init] at e
  change (1 : ℝ) * (3 / 2) = ↑(n+1) at e
  have t : (2 : ℝ) * ↑(n+1) = 3 := by linarith
  have u : (2 : ℕ) * (n+1) = 3 := by exact_mod_cast t
  omega
end RankWitness
open RankWitness
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,admissible,rfl,rfl⟩
  exact impossible y hy
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (gold p).feasible d x) ∧ ¬ (∃ y, (submitted p).feasible d y) := by
  refine ⟨q,d,accepted,True.intro,⟨x,admissible⟩,?_⟩
  rintro ⟨y,hy⟩
  exact impossible y hy
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
