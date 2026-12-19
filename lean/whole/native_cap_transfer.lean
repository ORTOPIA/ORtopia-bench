import WholeReference
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators Classical
namespace NativeCap
noncomputable section
abbrev par : Parameter := ⟨1,1,1,0,0⟩
def datum : Input par where
  day := fun _=>0
  meal := fun _=>false
  step := 1
  volume := 1
  elimination := fun _=>0
  growth := 0
  kill := fun _ _=>0
  decay := fun _ _=>0
  initial := fun _ _=>1
  asymptotic := fun _ _=>1
  surgeryAsymptotic := fun _=>1
  surgerySize := 1
  probability := fun _=>1
  heterogeneity := fun _ _=>0
  failure := 0
  effectiveThreshold := fun _=>0
  concentrationLimit := fun _=> -1
  initialWhite := 1
  fraction := fun _=>1
  threshold := fun _=>0
  delay := 0
  spacing := 1
  production := 0
  turnover := 0
  whiteKill := fun _=>0
  rateLimit := fun _=>1
  dailyLimit := fun _=>1
  pillSize := fun _=>1
  restDays := 0

theorem acceptsCap : (model par).accepts datum := by
  unfold model
  norm_num [par,datum]
  constructor
  · intro i j _;exact @Subsingleton.elim (Fin 1) inferInstance i j
  · intro i;change (0:Fin 1)=i;exact Subsingleton.elim _ _

theorem changeCap {p} (d : Input p) (c : D p → ℝ) :
    (model p).accepts {d with concentrationLimit:=c} ↔ (model p).accepts d := Iff.rfl

theorem differentDomain (submitted : Input par → Prop)
    (nonnegative : ∀ d,submitted d → ∀ drug,0≤d.concentrationLimit drug) :
    ∃ d,(model par).accepts d ∧ ¬submitted d := by
  refine ⟨datum,acceptsCap,?_⟩
  intro h
  have bound:=nonnegative datum h (Sum.inl 0)
  norm_num [datum] at bound

#print axioms differentDomain
#print axioms acceptsCap
#print axioms changeCap
end
end NativeCap
