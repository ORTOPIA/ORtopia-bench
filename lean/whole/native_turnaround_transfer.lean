import WholeReference
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
open WholeReference
namespace NativeTurnaround
noncomputable section
def schedule (n : ℕ) := (List.range n).map (fun t : ℕ => (t : ℝ)*100)
theorem increasing (n : ℕ) : (schedule n).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_range n).imp
  intro a b h
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (by norm_num)
def datum : Input () where
  interruption := 0
  duration := 100
  earliest := fun _=>[]
  disruptedCar := fun _ _=>0
  initialLocation := fun _=>9
  available := fun _=>0
  running := fun _ _=>90
  preparation := fun r=>if r then 60 else 30
  referenceEta := fun r=>schedule (if r then 180 else 171)
  minutes := 1
  normalOD := fun _ _ _ _=>0
  capacity := 100
  energy := fun _=>1
  distance := fun _=>1
  trainMass := 100
  passengerMass := 1
  energyPrice := 1
  distanceCost := 1
  timeCost := 1
  waitingCost := 1
  shortCost := 1
theorem accepted : (model ()).accepts datum := by
  unfold model
  refine ⟨by norm_num [datum],by norm_num [datum],by norm_num [datum],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [datum,schedule]
  · simp [datum,schedule]
  · intro r
    exact ⟨increasing _, by cases r <;> norm_num [datum]⟩
  · intro i;norm_num [datum]
  · intro c;norm_num [datum]
  · simp [datum]
  · simp [datum]
  · simp [datum]
  · simp [datum]
def represents (b : ℝ) (d : Input ()) := ∀ r, b = d.preparation r
theorem differentDomain : ∃ d,(model ()).accepts d ∧ ¬∃ b,represents b d := by
  refine ⟨datum,accepted,?_⟩
  rintro ⟨b,h⟩
  have e := (h false).symm.trans (h true)
  norm_num [datum] at e
#print axioms differentDomain
#print axioms accepted
#print axioms increasing
end
end NativeTurnaround
