import Mathlib
noncomputable section
namespace P0123Audit

/-
This uses the GENERAL indexed r_dec(i,u), r_acc(i,u) in reference.tex 22–23.
The archived zero-saving inputs explicitly described by line 33 are NOT
counterexamples. There are three stops, two trains with zero shifts,
a 64-minute horizon, base arrivals 1,21, and one minute at each served stop.
Both base running times are 10. Minimum headway 1. One scenario with
probability one, one passenger ready at 1 and travelling from first to last,
one module of capacity one per train at every stop, no direct departures.
Departure times 2 and 22 uniquely select the first train for this passenger.
Reference savings are 1 and 2 for the respective trains at the middle stop
in each direction (braking and acceleration).
-/

def legTimes (mid₁ mid₂ out₁ out₂ fin₁ fin₂ : ℝ) (skip : Bool) : Prop :=
  let s : ℝ := if skip then 1 else 0
  mid₁ = 2 + (10 - 1*s) ∧ mid₂ = 22 + (10 - 2*s) ∧
  out₁ = mid₁ + (1-s) ∧ out₂ = mid₂ + (1-s) ∧
  fin₁ = out₁ + (10 - 1*s) ∧ fin₂ = out₂ + (10 - 2*s) ∧
  1 ≤ mid₁ ∧ 1 ≤ mid₂ ∧ fin₁+1 ≤ 64 ∧ fin₂+1 ≤ 64 ∧
  2+1 ≤ (22:ℝ) ∧ out₁+1 ≤ out₂ ∧ fin₁+1+1 ≤ fin₂+1 ∧
  1 ≤ (2:ℝ) ∧ 2 < (22:ℝ) ∧ 0 ≤ fin₁-2

-- Stock after all coincident events at minute t, initially zero.
def stock (a b c d t : ℝ) : ℝ :=
  (if a ≤ t then 1 else 0) - (if b ≤ t then 1 else 0)
  + (if c ≤ t then 1 else 0) - (if d ≤ t then 1 else 0)
def fits (a b c d : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ stock a b c d t ∧ stock a b c d t ≤ 1

-- Even if the base running times at minutes 2 and 22 were recalibrated
-- once for this input, one common braking saving cannot fit both timetables.
def firstSegment (r₂ r₂₂ dec mid₁ mid₂ : ℝ) (skip : Bool) : Prop :=
  let s : ℝ := if skip then 1 else 0
  mid₁ = 2 + (r₂ - dec*s) ∧ mid₂ = 22 + (r₂₂ - dec*s)

theorem generalTimetableMismatch :
    legTimes 12 32 13 33 23 43 false ∧ fits 12 13 32 33 ∧
    legTimes 11 30 11 30 20 38 true ∧ fits 11 11 30 30 ∧
    ¬ ∃ r r' d, firstSegment r r' d 12 32 false ∧
                 firstSegment r r' d 11 30 true := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [legTimes]
  · intro t
    unfold stock
    split_ifs <;> constructor <;> linarith
  · norm_num [legTimes]
  · intro t
    simp [stock]
  · rintro ⟨r, r', d, h, k⟩
    norm_num [firstSegment] at h k
    rcases h with ⟨h₁,h₂⟩
    rcases k with ⟨k₁,k₂⟩
    linarith

end P0123Audit
#print axioms P0123Audit.generalTimetableMismatch
