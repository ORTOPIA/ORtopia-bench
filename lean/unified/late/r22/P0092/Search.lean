import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
noncomputable section
open Classical
set_option maxRecDepth 4500

namespace Rail
-- Zero initial turns are expressly permitted. Use step numbers along travel:
-- 0=origin, 7=entry to the blocked 8--9 arc, 8=control, 15=terminus.
abbrev Station := Fin 16
abbrev Train := Fin 47
def count (r : Bool) : ℕ := if r then 171 else 180
def place (r : Bool) (n : Station) : ℕ := if r then n.val+1 else 16-n.val
def normal (r : Bool) (j : ℕ) (n : Station) : ℝ :=
  20000-100*((count r:ℝ)-j)+50*n.val
def actual (_r : Bool) (n : Station) : ℝ := 19900+50*n.val
def assigned (r : Bool) : Train := if r then 0 else 1
def stock (a : Train) : ℕ := if a.val=1 then 16 else 1
def ready (a : Train) : ℝ := if a.val<2 then 0 else 30000
-- initial, waiting, ratio, unload, conserve, limits.
-- One passenger at each origin wants the next station. Zero arrival rate
-- and no normal service before T0. Indices here are in travel order.
def queue (i j : Station) : ℝ := if i.val=0 ∧ j.val=1 then 1 else 0
def after (i j : Station) : ℝ := queue i j
def off (i j : Station) : ℝ := if i=j then 0 else if i.val=0 then 0 else
  after ⟨i.val-1,by omega⟩ j
def boardable (i : Station) : ℝ := if i.val=0 then 1 else 0
def ratio (i : Station) : ℝ :=
  if boardable i=0 then 0 else min 1 (100/boardable i)
theorem loads (i j : Station) :
    off i j=0 ∧ (if i.val<j.val then ratio i*queue i j else 0)=queue i j ∧
    0 ≤ after i j ∧ after i j ≤ 100 ∧ (i.val=15 → after i j=0) := by
  by_cases a : i.val=0
  · by_cases b : j.val=1
    · norm_num [off,after,queue,ratio,boardable,a,b]
    · simp [off,after,queue,ratio,boardable,a,b]
  · have z : off i j=0 := by
      unfold off
      split
      · rfl
      · rename_i ne
        unfold after queue
        split
        · rename_i h
          simp only at h
          exact False.elim (ne (Fin.ext (by omega)))
        · rfl
    simp [z,after,queue,a]
-- data, normal, select, routes, anchor, propagate, endpoints, fifo, finaltrip.
-- T0=tb=0, clearance 20000, running 25 s, dwell 25 s, turn 180 s.
def entryPlan (r : Bool) :=
  (∀ j, j < count r → ∀ i, 0 ≤ normal r j i ∧ normal r j 0 < 20000) ∧
  (∀ j k, j < k → k < count r → ∀ i, normal r j i + 100 ≤ normal r k i) ∧
  (∀ j (i l : Station), l.val=i.val+1 → normal r j l=normal r j i+25+25) ∧
  (∀ i l : Station, l.val=i.val+1 → actual r l=actual r i+25+25) ∧
  0 ≤ actual r 0 ∧ 20000 ≤ actual r 7 ∧ 20000 ≤ actual r 8-180-25 ∧
  stock (assigned r)=place r 0 ∧ ready (assigned r)≤actual r 0 ∧
  (∀ a, stock a=place r 0 → ready (assigned r) ≤ ready a) ∧
  (∃ j, j<count r ∧ ∀ i, actual r i = normal r j i)
theorem timely (r : Bool) : entryPlan r := by
  have hi : count r ≤ 180 := by cases r <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj i
    have hj' : (j:ℝ)+1 ≤ count r := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have hh : (count r:ℝ) ≤ 180 := by exact_mod_cast hi
    norm_num [normal]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) i.val]
  · intro j k hj _ i
    have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hj)
    unfold normal
    linarith
  · intro j i l e
    have ee : (l.val:ℝ)=i.val+1 := by exact_mod_cast e
    unfold normal
    rw [ee]
    ring
  · intro i l e
    have ee : (l.val:ℝ)=i.val+1 := by exact_mod_cast e
    unfold actual
    rw [ee]
    ring
  · norm_num [actual]
  · norm_num [actual,show (7 : Station).val = 7 by decide]
  · norm_num [actual,show (8 : Station).val = 8 by decide]
  · cases r <;> decide
  · cases r <;> norm_num [assigned,ready,actual]
  · intro a _
    cases r <;> norm_num [assigned,ready] <;> split <;> norm_num
  · cases r
    · exact ⟨179,by decide,fun i => by norm_num [actual,normal,count]⟩
    · exact ⟨170,by decide,fun i => by norm_num [actual,normal,count]⟩
-- No number of intermediate services can repair the final regular start.
def terminalStart (r : Bool) :=
  ∃ j, j < count r ∧ ∃ t : Station → ℝ, (∀ n, t n=normal r j n) ∧ 20000 ≤ t 0
theorem noFinal (r : Bool) : ¬ terminalStart r := by
  rintro ⟨j,hj,t,he,h⟩
  rw [he] at h
  exact (not_lt.mpr h) (((timely r).1 j hj 0).2)
theorem separation :
    (∀ r, entryPlan r) ∧ assigned false ≠ assigned true ∧ (∀ r, ¬ terminalStart r) :=
  ⟨timely, by decide, noFinal⟩
#print axioms loads
#print axioms separation
end Rail
end
