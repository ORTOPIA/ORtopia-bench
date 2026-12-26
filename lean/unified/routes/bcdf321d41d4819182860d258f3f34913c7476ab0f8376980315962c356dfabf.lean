import Proof
-- counter 公开 hasAverageLimit 可恒为假，导致全部拒绝；零成本可行反馈在提交模型中直接极限验证为 0。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open Fleet
namespace Hydrogen
abbrev q : GParam := ⟨Unit,1⟩
def d : GInput q := ⟨1,0,1,0,0,0,0,0,0,1,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ _ => 0,fun _ _ _ => 0,fun g => g (),fun _ => 0,fun _ => False⟩
def f : Feedback q := fun _ _ => ⟨0,fun _ => 0,fun _ => 0⟩
theorem accepted : (gold q).accepts d :=
  ⟨by decide,⟨le_rfl,zero_le_one,zero_lt_one⟩,fun _ => ⟨le_rfl,zero_le_one,le_rfl⟩,
    fun _ _ => ⟨le_rfl,fun _ => le_rfl⟩⟩
theorem admiss : admissible d f := by
  intro n y
  refine ⟨?_,fun _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩⟩
  intro h
  refine ⟨le_rfl,?_,?_,?_⟩
  · simpa [f] using h.1.1
  · simp [f,d]
  · intro i
    refine ⟨le_rfl,?_,?_⟩
    · simpa [f] using (h.2 i).2
    · simp [f]
theorem zeroCost (n : Nat) (w : q.Omega) : cumulative d f n w = 0 := by
  simp [cumulative,cost,d,f]
theorem feasible : (submitted q).feasible d (f,0) := by
  refine (frozen d f 0).1.mpr ⟨admiss,?_,?_⟩
  · intro n hn
    refine ⟨0,fun m => ?_⟩
    change min |cumulative d f n ()| (m:ℝ) ≤ 0
    simp [zeroCost]
  · intro e he
    refine ⟨0,fun n hn _ => ?_⟩
    change |cumulative d f n () / (n:ℝ) - 0| < e
    simpa [zeroCost] using he
end Hydrogen
open Hydrogen
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_,_⟩ := ((h q).2 d accepted _ _).mpr ⟨(f,0),feasible,rfl,rfl⟩
  exact hy.2.2.2.2.2
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (submitted p).feasible d x) ∧ ¬ (∃ y, (gold p).feasible d y) := by
  refine ⟨q,d,accepted,True.intro,⟨(f,0),feasible⟩,?_⟩
  rintro ⟨y,hy⟩
  exact hy.2.2.2.2.2
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
