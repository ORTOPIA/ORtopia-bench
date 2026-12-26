import CheckSubmission
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace R20Probe
open WholeReference Traffic
open scoped BigOperators
noncomputable section

-- Two manually driven vehicles are both drifting from lane 2 into the
-- same gap in lane 1. Swapping the two adjacency lists changes feasibility.
abbrev p : Parameter := ⟨1,2,1⟩
def d : Input p where
  road := fun _ => 0
  lanes := fun _ => 2
  lane := fun _ => 2
  phase := fun _ _ => 0
  currentGreen := fun i => if i.val < 4 then 0 else 4
  elapsed := fun _ => 0
  loss := fun _ => 0
  minGreen := fun _ => 1
  maxGreen := fun _ => 1
  cav := fun _ => false
  prohibited := fun _ => false
  enteredRed := fun _ => false
  targets := fun _ => {2}
  possible := fun _ => {1,2}
  position := fun _ => 0
  speed := fun _ => 1
  stopDistance := fun _ => 1
  lateralSpeed := fun _ => -1
  offset := fun _ => -1
  accelDistance := fun _ => 0
  decelDistance := fun _ => 0
  speedLimit := 1
  passSpeed := 1
  maxAccel := 1
  maxDecel := 1
  changeSpeed := 1
  avgCav := 1
  avgOther := 1
  length := 1
  minGap := 1
  headway := 1
  dischargeHeadway := 1
  clearDistance := 0
  bigM := 10
  ahead := fun _ _ => ∅
  immediateAhead := fun _ _ => none
  immediateBehind := fun _ _ => none
  gapLeft := fun _ => Finset.univ
  gapRight := fun _ => ∅
  gapRoad := fun _ => 0
  gapLane := fun _ => 1
  preSafe := fun _ _ => true
  preSpeed := fun _ _ => true
  preClear := fun _ _ => true

def z : Decision p := ⟨⟨fun _ => 1,fun _ => 2,fun _ => 1⟩, fun _ => true,fun _ => true⟩
theorem legal : (model p).accepts d := by
  refine ⟨?_, by norm_num [d]⟩
  intro i
  constructor
  · dsimp [d]; split <;> simp <;> omega
  · intro j h
    dsimp [d]
    split <;> split <;> first | rfl | omega

theorem consistent : coherent d := by
  norm_num [coherent, eligible, d]

theorem noReference : ¬ ∃ y, (model p).feasible d y := by
  rintro ⟨y,hy⟩
  have hm (v : Car p) : y.action v = 2 := by
    have h := (hy.2.2 v).1.2.2.2.1 rfl
    norm_num [d] at h
    exact h
  have hg := hy.2.1 0
  norm_num [d,indicator,hm, p, Car, Fin.sum_univ_succ] at hg

theorem lights : signal d z.toPlan := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [cycle,z,Phase,Fin.sum_univ_succ] <;> decide
  · norm_num [cycle,z,Phase,Fin.sum_univ_succ] <;> decide
  · intro block; fin_cases block <;> norm_num [z,Phase,Fin.sum_univ_succ] <;> decide
  · intro i
    refine ⟨by norm_num [z],by norm_num [z,d],by norm_num [z,d],?_,?_⟩
    · unfold remainingGreen bit; split <;> norm_num [z,d]
    · unfold remainingRed
      apply mul_nonneg
      · unfold bit;split <;> norm_num
      apply add_nonneg
      · unfold remainingGreen bit; split <;> norm_num [z,d]
      apply Finset.sum_nonneg; intro j _; split <;> norm_num [z]

theorem submittedWorks : ∃ y, (submitted p).feasible d y := by
  have hd := legal
  have s := lights
  have c := (cycleEq z.toPlan).mpr ⟨s.2.1,s.2.2.1⟩
  let g := remainingGreen d z.toPlan
  let r := remainingRed d z.toPlan
  have f : form d z.toPlan g r := fun i =>
    ⟨⟨(s.2.2.2 i).2.1,(s.2.2.2 i).2.2.1⟩,(s.2.2.2 i).2.2.2.1,(s.2.2.2 i).2.2.2.2,
      remG d z.toPlan i,remR d z.toPlan hd i⟩
  have av (v : Car p) : actionRules d z.toPlan v := by
    norm_num [actionRules,d,z,target] <;> decide
  have bv (v : Car p) : arrival d z v := by
    norm_num [arrival, d, z, discharge, remainingGreen, remainingRed, green, bit,
      cycle, Phase, Fin.sum_univ_succ] <;> decide
  have a := fun v => (action d z.toPlan v hd consistent).mp (av v)
  have b := fun v => (compare d v z hd).mp (bv v)
  refine ⟨pack z g r,?_⟩
  dsimp only [submitted,pack]
  refine ⟨c,f,fun v => (a v).1,fun v => (a v).2.1,fun v => (a v).2.2.1,fun v => (a v).2.2.2.1,
    fun v j w => (a v).2.2.2.2 j ⟨⟨w.1,w.2.1⟩,w.2.2⟩,?_,fun v => (b v).1,?_,
    fun v => (b v).2.2.1,fun v => (b v).2.2.2.1,
    fun v => (b v).2.2.2.2.1,fun v => (b v).2.2.2.2.2.1,fun v => (b v).2.2.2.2.2.2.1,
    fun v => (b v).2.2.2.2.2.2.2⟩
  · norm_num [d,z]
  · simp only [ge_iff_le,Nat.zero_le,true_and]
    exact fun v => (b v).2.1

theorem checked : (model p).accepts d ∧ (∃ y, (submitted p).feasible d y) ∧
    ¬ (∃ y, (model p).feasible d y) := ⟨legal, submittedWorks, noReference⟩
#print axioms checked
end
end R20Probe
