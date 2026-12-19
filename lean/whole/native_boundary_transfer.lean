import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open private exciting sample from WholeReference
open scoped BigOperators Classical
namespace NativeBoundary
noncomputable section
abbrev par : Parameter := ⟨2,1,1,fun _=>0,fun _=>7⟩
def pulse (r : Fin 7) : ℝ := if r.val=3 then 1 else 0
theorem pulseRank : exciting pulse 4 := by
  intro z hz r
  have pick:=hz (⟨3-r.val,by omega⟩)
  fin_cases r <;> norm_num [Fin.sum_univ_four,Fin.sum_univ_succ,sample,pulse] at pick ⊢ <;> exact pick

def datum : Input par where
  recordedControl := fun _=>pulse
  recordedReference := fun _ _=>0
  recordedOutput := fun _ _ _=>0
  pastControl := fun _ _=>0
  pastReference := fun i _=>if i.val=1 then 1 else 0
  pastOutput := fun _ _ _=>0
  equilibriumSpacing := 1
  spacingLow := -1
  spacingHigh := 1
  accelLow := -1
  accelHigh := 1
  speedWeight := 1
  spaceWeight := 1
  accelWeight := 1
  coefficientWeight := fun _=>1
  mismatchWeight := fun _=>1

theorem acceptsHistory : (model par).accepts datum := by
  unfold model
  norm_num [par,datum,pulseRank]

/-- On two consecutive zero-follower subsystems, the p-1 output coordinate in
    the one-based submission is the last-speed coordinate (zero in Lean). -/
def consistent (d : Input par) : Prop :=
 d.pastReference (1:Fin 2) 0 = d.pastOutput (0:Fin 2) 0 (0:Fin 2)

theorem differentDomain (submitted : Input par→Prop) (row : ∀ d,submitted d → consistent d) :
    ∃ d,(model par).accepts d ∧ ¬submitted d := by
  refine ⟨datum,acceptsHistory,?_⟩
  intro h
  have eq:=row datum h
  norm_num [consistent,datum] at eq

#print axioms differentDomain
#print axioms acceptsHistory
#print axioms pulseRank
end
end NativeBoundary
