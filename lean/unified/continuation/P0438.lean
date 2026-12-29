import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace VoltageSigns
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- Both voltage-deviation coordinates are public. With generation fixed
   at zero, a change from 1 to 2 uses the true coordinate in the reference,
   whereas the submission subtracts that coordinate. -/
abbrev p : Parameter := ⟨1,1,0,1⟩
def d : Input p where
  refBus := 0
  endpoint := fun _ _ => 0
  genBus := fun _ => 0
  onlineLine := fun _ _ => true
  onlineGen := fun _ _ => true
  voltageBound := fun _ _ h => if h then 2 else 1
  genBound := fun _ _ _ => 0
  shuntBound := fun _ _ => 0
  load := fun _ _ => 0
  droop := fun _ => 0
  rating := fun _ _ => 1
  conductance := fun _ => 0
  susceptance := fun _ => 0
  charge := fun _ => 0
  generationCost := fun _ _ => 0
  linePenalty := fun _ t => t
  busPenalty := fun _ _ t => |t|
def x : Plan p where
  voltage := fun _ s => if s.isSome then 2 else 1
  angle := fun _ _ => 0
  generation := fun _ _ _ => 0
  flow := fun _ _ _ _ => 0
  shunt := fun _ _ => 0
  frequencyDrop := fun _ => 0
  voltageDeviation := fun _ _ b => if b then 1 else 0
  genDeviation := fun _ _ _ => 0
  overload := fun _ _ _ => 0
  residual := fun _ _ _ => 0
theorem legal : (model p).accepts d := by
  refine ⟨Nat.zero_lt_one,?_,fun _ => le_rfl,fun e => Fin.elim0 e,?_⟩
  · intro i
    norm_num [d]
  · intro i q
    refine ⟨?_,fun a => abs_neg a,?_⟩
    · intro a b w _ _ hw hu
      change |w*a+(1-w)*b| ≤ w*|a|+(1-w)*|b|
      refine (abs_add _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hu)]
    · rintro ⟨a,b,h⟩
      have e := h 0
      have e₁ := h 1
      have e₂ := h (-1)
      norm_num [d] at e e₁ e₂
      linarith
theorem good : (model p).feasible d x := by
  refine ⟨⟨?_,?_,?_⟩,⟨fun e => Fin.elim0 e,?_⟩⟩
  · intro g s q
    cases s <;> exact ⟨le_rfl,le_rfl⟩
  · intro g k
    refine ⟨?_,⟨le_rfl,?_,?_⟩,⟨zero_le_one,?_,?_⟩,?_,⟨le_rfl,?_,?_⟩,⟨le_rfl,?_,?_⟩⟩ <;>
      norm_num [x,d]
  · intro n k h
    exact (h ⟨0,Subsingleton.elim _ _,rfl⟩).elim
  · intro s
    refine ⟨rfl,?_⟩
    intro n
    refine ⟨⟨?_,?_⟩,⟨le_rfl,le_rfl⟩,?_⟩
    · cases s <;> norm_num [x,d]
    · cases s <;> norm_num [x,d]
    · intro q
      simp [x,d]
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  have z := (h.2.2.2.1 0 0 rfl).1
  norm_num [x,d] at z
end
end VoltageSigns

open VoltageSigns
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
