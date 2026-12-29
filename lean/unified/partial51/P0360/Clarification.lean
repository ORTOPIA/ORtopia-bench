import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DefectP0360
abbrev par : Parameter := ⟨5,fun _ => 1⟩
def d : Input par := ⟨fun _ _ => 300,fun _ _ => 20,
  fun s j => 320*s.val+20+300*j.val,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => 0,fun j => 300*j.val,fun s => 320*s.val-280,fun _ _ => 0,
  fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
def x : State par := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩,
  fun s j => 320*s.val+300*j.val,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => ⟨0,by exact Nat.zero_lt_one⟩,fun _ _ => 250⟩

theorem accepted : (model par).accepts d := by
  refine ⟨by norm_num [d],?_⟩
  intro s
  refine ⟨by exact Nat.zero_lt_one,?_,by norm_num [d]⟩
  intro a b h
  have e : a = b := @Subsingleton.elim (Fin 1) _ _ _
  exact False.elim (h.ne e)

theorem times : timetable d x := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j; simp [d,x]
  · intro s j
    refine ⟨?_,by norm_num [x],by norm_num [x],by norm_num [d,x,run],?_⟩
    · simp [depart,d,x,dwell,run]; ring
    · intro a _; exact le_of_eq (@Subsingleton.elim (Fin 1) _ _ _)
  · intro j; norm_num [d,x,run]
  · intro s j
    refine ⟨by norm_num [x],by norm_num [x],by norm_num [d,x,dwell],?_⟩
    induction j using Fin.cases with
    | zero => norm_num [gap,previousTrain,depart,d,x,dwell]
    | succ j => norm_num [gap,previousTrain,depart,d,x,dwell]; linarith

theorem people : passengers d x := by
  intro s j
  have hi : incoming x s j = 0 := by
    induction s using Fin.cases <;> simp [incoming,previousStation,x]
  have hw : waitingBefore d x s j = 0 := by
    induction j using Fin.cases <;> simp [waitingBefore,previousTrain,d,x]
  simp only [alight,hi,hw]
  norm_num [d,x,dwell]

theorem energy : energies d x := by
  constructor
  · intro s j k
    exact ⟨le_rfl,mul_nonneg (by norm_num) (le_max_left _ _)⟩
  · intro s j
    have hst : stored x s j = 250 := by
      induction j using Fin.cases <;> simp [stored,previousTrain,x]
    have hB : braking d x s j = 0 := by
      induction s using Fin.cases <;> simp [braking,inbound,d,x]
    have hT : traction d x s j = 0 := by simp [traction,outbound,d,x]
    have hA : 0 ≤ auxiliary x s j := by
      induction s using Fin.cases <;> norm_num [auxiliary,x]
      linarith
    simp only [taken,saved,hst,hB,hT,hA]
    norm_num [sent,received,x]

theorem reachable : PlanGraph.Reachable (model par) d x.toPlan ((model par).value d x) :=
  ⟨x,⟨times,people,energy⟩,rfl,rfl⟩

theorem officialInitial : stored x 0 0 = 250 := rfl
theorem noPredecessor :
    ¬ ∃ pred : Fin 6 → Fin 6, ∀ j, (pred j).val + 1 = (j.val + 1) - 1 := by
  rintro ⟨p,h⟩; have := h 0; omega

def take0 (missing : ℝ) := min ((9/10)*missing) (max 0 (200*(1/10)-0))
theorem firstTakeDiffers : take0 0 = 0 ∧ take0 250 = 20 := by norm_num [take0]

end DefectP0360
end
#print axioms DefectP0360.accepted
#print axioms DefectP0360.times
#print axioms DefectP0360.people
#print axioms DefectP0360.energy
#print axioms DefectP0360.reachable
#print axioms DefectP0360.officialInitial
#print axioms DefectP0360.noPredecessor
#print axioms DefectP0360.firstTakeDiffers
