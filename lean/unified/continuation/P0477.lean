import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace GapSign
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

abbrev p : Parameter := ⟨0⟩
def d : Input p := ⟨1,0,1,1,1,0,1,0,1,1/2,1/2,0,1,
  fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 1,
  fun _ _ _ => 0, fun _ _ _ => 0⟩
def unitM : Mat 4 := fun i j => if i = j then 1 else 0
def x : Decision p := ⟨fun _ => 0, fun _ _ => 0,fun _ => unitM,fun _ _ _ => 0,
  fun _ _ => 0, fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ _ => 0⟩
theorem legal : (model p).accepts d := by
  norm_num [model,d,psd,sym,dot,act]
theorem unit_psd : psd unitM := by
  constructor
  · intro i j
    simp [unitM,eq_comm]
  · intro z
    unfold dot
    apply Finset.sum_nonneg
    intro i _
    simp [act,unitM,ite_mul,mul_self_nonneg]
theorem good : (model p).feasible d x := by
  refine ⟨rfl,fun t => ⟨unit_psd,?_⟩⟩
  norm_num [d,x,bordered,psd,sym,act,dot,unitM]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y) : False := by
  have hgap := h.2.2.2.2.2.2.2.2.2.2.2.2 (0 : Stage p)
  have hi := h.1
  change y.1.1.2 0 = d.current at hi
  rw [show (0 : Stage p).castSucc = (0 : Date p) from rfl, hi] at hgap
  norm_num [d] at hgap
end
end GapSign
open GapSign
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_⟩ := ((h p).2 d legal x.accel ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy
#print axioms verified
