import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ZeroWaitCost
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- Unconstrained by the public accepts predicate, waiting cost may vanish.
   Then both threshold expressions are definitionally the same, but the
   submission forces that single number to equal both 1 and 0. -/
abbrev p : Parameter := ⟨Unit,Unit⟩
def d : Input p where
  cap := 1
  rate := 1
  usage := fun a => a - a^2/2
  marginal := fun a => 1-a
  inverse := fun a => 1-a
  waitCost := fun _ => 0
  start := ()
  point := fun _ _ => ()
  pre := id
  predictable := fun f => ∀ t, f t = f ()
  adapted := fun f => ∀ t, f t = f ()
  arrivalSumTo := fun _ f => f ()
  timeIntegralTo := fun _ f => f ()
  expect := fun _ f => f ()
  limitInferior := fun f => f 1
def x : Plan p := ⟨fun _ => 1,fun _ => 0⟩
theorem legal : (model p).accepts d := by
  refine ⟨by norm_num [d],?_,?_⟩
  · intro v hv
    change 0 ≤ v ∧ v ≤ 1 at hv
    simp only [d]
    obtain ⟨hl,hu⟩ := hv
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · intro v hv
    simp only [d] at hv ⊢
    obtain ⟨hl,hu⟩ := hv
    refine ⟨?_,?_,?_⟩ <;> linarith
theorem good : (model p).feasible d x := by
  unfold model
  norm_num [x,d]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (_he : (submitted p).observe d y = x) : False := by
  have eq : d.marginal 0 = 0 := h.1.1.symm.trans h.1.2.1
  norm_num [d] at eq
end
end ZeroWaitCost

open ZeroWaitCost
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
