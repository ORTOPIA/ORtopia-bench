set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
noncomputable section
open WholeReference Metro
open scoped BigOperators
namespace Domain37

-- One line, two ordered visits, one train, one period and one scenario.
-- Offsets are increasing. Alighting at visit 2 and boarding at visit 1
-- coincide on the time grid. The service cannot be retimed.
abbrev railP : Parameter := ⟨1,fun _ => 2,1,1,fun _ => 1⟩
def instance412 : Input railP where
  prob := fun _ => 1
  offset := fun _ i => i.val
  dwell := fun _ i => i.val
  lowCount := fun _ => 1
  highCount := fun _ => 1
  lowGap := fun _ => 1
  highGap := fun _ => 1
  cap := fun _ => 1
  cost := fun _ => 1
  arrival := fun _ _ i _ => if i.val = 0 then 1 else 0
  alightFraction := fun _ _ i => if i.val = 0 then 0 else 1
  walk := fun _ _ _ _ => none
  fraction := fun _ _ _ _ => 0
  step := 1
  terminalWeight := 1
  passengerWeight := 1

def ride : Plan railP where
  count := fun _ => 1
  depart := fun _ _ => 1
  board := fun _ _ _ i => if i.val = 0 then 1 else 0
  alight := fun _ _ _ i => if i.val = 1 then 1 else 0
  load := fun _ _ _ i => if i.val = 0 then 1 else 0

local notation "line" => (0 : Line railP)
local notation "train" => (0 : Train line)
local notation "firstStop" => (0 : Visit line)
local notation "lastStop" => (1 : Visit line)
local notation "scene" => (0 : Sc railP)

theorem admissible : (model railP).accepts instance412 := by
  change valid instance412
  norm_num [valid,instance412,railP,Line,Sc,Visit,Tick,Fin.forall_fin_succ,Fin.sum_univ_succ]

theorem timing :
    0 < railP.lines ∧ 0 < railP.slots line ∧ 0 < railP.periods ∧
    instance412.offset line firstStop < instance412.offset line lastStop ∧
    B instance412 ride line firstStop train = A instance412 ride line lastStop train ∧
    (∀ l (i j : Visit l), i.val+1 = j.val →
        instance412.offset l i + instance412.dwell l j ≤ instance412.offset l j) := by
  norm_num [instance412,railP,Line,Train,Visit,B,A,ride,Fin.forall_fin_succ]

theorem rides : (model railP).feasible instance412 ride := by
  change timetable instance412 ride ∧ passengerFlow instance412 ride
  refine ⟨?_,?_,?_⟩
  · norm_num [timetable,instance412,ride,railP,Line,Sc,Train,Visit,Tick,Fin.forall_fin_succ]
  · norm_num [instance412,ride,queue,boardAt,railP,Line,Sc,Train,Visit,Tick,
      Fin.forall_fin_succ,Fin.sum_univ_succ]
  · norm_num [instance412,ride,queue,boardAt,railP,Line,Sc,Train,Visit,Tick,
      Fin.forall_fin_succ,Fin.sum_univ_succ]
    intro t
    split_ifs <;> omega

theorem oneArrival : (Finset.univ.filter (fun i : Fin 2 => i.val = 0)).card = 1 := by decide

theorem referenceValue : (model railP).value instance412 ride = (3 : ℝ)/2 := by
  dsimp only [WholeReference.model]
  norm_num [waiting,finalQueue,instance412,ride,railP,Line,Sc,Train,Visit,Tick,Fin.sum_univ_succ]
  rw [oneArrival]
  norm_num

-- Current submission enforces nonnegative train occupancy after alighting,
-- before boarding. With this tie it cannot carry that passenger.
theorem bound (y : (_root_.submitted railP).Raw instance412)
    (hy : (_root_.submitted railP).feasible instance412 y) :
    (_root_.submitted railP).value instance412 y = (5 : ℝ)/2 := by
  obtain ⟨x,w,f⟩ := y
  have h := (bind instance412 x w f).mp hy
  have q := back instance412 x w admissible f h
  have cnt : x.count line = 1 := le_antisymm (q.1.1 line).2 (q.1.1 line).1
  have run : (train).val < x.count line := by rw [cnt]; decide
  have dep : x.depart line train = 1 := by
    have a := active instance412 x q.1 line run
    exact le_antisymm a.2.1 a.1
  have event : evt instance412 x 1 := by
    refine Or.inl ⟨line,firstStop,0,?_⟩
    norm_num [D,instance412]
  have safeOn := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 scene line train 1 0 event).1
  norm_num [N,atT,A,B,dep,instance412,Visit,Fin.sum_univ_succ] at safeOn
  have a := Eq.mp (if_pos run) (q.2.1 scene line train firstStop)
  have b := Eq.mp (if_pos run) (q.2.1 scene line train lastStop)
  have fa := a.2.2.1
  have fb := b.1
  have fc := b.2.2.1
  have fd := b.2.2.2.2.1 rfl
  norm_num [instance412,Visit,Fin.sum_univ_succ] at fa fb fc
  have zero : (x.alight scene line train firstStop : ℝ) +
      x.alight scene line train lastStop ≤ 0 := by linarith
  have none : x.alight scene line train firstStop + x.alight scene line train lastStop ≤ 0 :=
    by exact_mod_cast zero
  have board0 : x.board scene line train firstStop = 0 := by omega
  have board1 : x.board scene line train lastStop = 0 := by omega
  have hw := h.2.2.2.2.2.2.2.1
  have hf := h.2.2.2.2.2.2.2.2.2.2.1.2
  rw [bill instance412 x w admissible hw hf (pad instance412 x q.2)]
  dsimp only [gold,WholeReference.model]
  norm_num [waiting,finalQueue,instance412,railP,Line,Sc,Train,Visit,Tick,
    Fin.sum_univ_succ,board0,board1,cnt]
  rw [oneArrival]
  norm_num

theorem separation :
    (model railP).accepts instance412 ∧
    (∃ x, (model railP).feasible instance412 x ∧ (model railP).value instance412 x = (3 : ℝ)/2) ∧
    (∀ y, (_root_.submitted railP).feasible instance412 y →
      (5 : ℝ)/2 ≤ (_root_.submitted railP).value instance412 y) ∧
    (model railP).sense = .min ∧ (_root_.submitted railP).sense = .min ∧
    (3 : ℝ)/2 < 5/2 :=
  ⟨admissible,⟨ride,rides,referenceValue⟩,fun y h => (bound y h).ge,rfl,rfl,by norm_num⟩

end Domain37
end
#print axioms Domain37.admissible
#print axioms Domain37.timing
#print axioms Domain37.rides
#print axioms Domain37.oneArrival
#print axioms Domain37.referenceValue
#print axioms Domain37.bound
#print axioms Domain37.separation
