import Mathlib.Analysis.SpecialFunctions.Integrals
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

namespace Rail
noncomputable section
open scoped BigOperators
open MeasureTheory
theorem passengers (i : Station) :
    (∑ j, if i.val < j.val then queue i j else 0)=boardable i ∧
    (∑ j, after i j)=boardable i ∧ (∑ j, off i j)=0 := by
  have a (j : Station) : queue i j = (if j=(1:Station) then boardable i else 0) := by
    by_cases hi : i.val=0 <;> simp [queue,boardable,hi,Fin.ext_iff,
      show (1:Station).val=1 by decide]
  have b (j : Station) : (if i.val<j.val then queue i j else 0) = queue i j := by
    split
    · rfl
    · rename_i h
      have ne : ¬ (i.val=0 ∧ j.val=1) := by omega
      simp [queue,ne]
  have c (j : Station) := (loads i j).1
  simp only [b,after]
  simp [a,c]
def waitingCost (r : Bool) :=
  ∑ i : Station, ∑ j : Station, ∫ _t in (0:ℝ)..actual r i, queue i j
theorem area (r : Bool) : waitingCost r = 19900 := by
  have d (i : Station) : (∑ j, queue i j)=boardable i := (passengers i).2.1
  have f (i : Station) : actual r i * boardable i = if i=(0:Station) then 19900 else 0 := by
    by_cases eq : i=(0:Station)
    · norm_num [eq,actual,boardable]
    · have n : i.val≠0 := fun h => eq (Fin.ext h)
      simp [boardable,n,eq]
  simp only [waitingCost,intervalIntegral.integral_const,sub_zero,smul_eq_mul,←Finset.mul_sum,d,f]
  simp
def arcCost (r : Bool) (k : Fin 15) :=
  let i : Station := ⟨k.val, by omega⟩
  let j : Station := ⟨k.val+1, by omega⟩
  (100+(∑ w, after i w)) + 1 + (actual r j-actual r i)
theorem runningCost (r : Bool) : (∑ k, arcCost r k)=2266 := by
  have eq (k : Fin 15) : arcCost r k = 151 + if k=0 then 1 else 0 := by
    let i : Station := ⟨k.val, by omega⟩
    let j : Station := ⟨k.val+1, by omega⟩
    have e : actual r j=actual r i+25+25 :=
      (timely r).2.2.2.1 i j rfl
    have b : boardable i = if k=0 then 1 else 0 := by simp [i,boardable,Fin.ext_iff]
    change 100+(∑ w, after i w)+1+(actual r j-actual r i)=_
    rw [(passengers i).2.1,e,b]
    ring
  simp only [eq,Finset.sum_add_distrib]
  norm_num
def expense (r : Bool) := waitingCost r + ∑ k, arcCost r k
def leftover (i j : Station) :=
  queue i j - if i.val<j.val then ratio i * queue i j else 0
theorem costWitness :
    (∀ r, entryPlan r) ∧ assigned false ≠ assigned true ∧
    (∀ i j, leftover i j=0) ∧ expense true+expense false=44332 ∧
    (∀ r, ¬ terminalStart r) := by
  refine ⟨timely,by decide,?_,?_,noFinal⟩
  · intro i j
    exact sub_eq_zero.mpr (loads i j).2.1.symm
  · norm_num [expense,area,runningCost]
#print axioms costWitness
end
end Rail
namespace ODEvents
noncomputable section
open MeasureTheory Rail
open scoped BigOperators
inductive Kind where | first | loop | regular
  deriving DecidableEq
structure Data where
  start : ℝ
  duration : ℝ
  left : ℕ
  right : ℕ
  blocked : ℕ → ℕ → Prop
  nInitial : Bool → ℕ
  earliest : Bool → ℕ → ℝ
  gap : Bool → ℕ → ℝ
  eta : Bool → ℕ → ℝ
  assigned : Bool → ℕ → Train
  total : Bool → ℕ
  rate : Bool → Station → Station → ℝ → ℝ
def clear (d : Data) := d.start+d.duration
def geometry (d : Data) := 1<d.left ∧ d.left<d.right ∧ d.right<16 ∧ 0≤d.duration ∧
  (∀ i j, d.blocked i j ↔ d.blocked j i) ∧ (∃ i j, d.blocked i j) ∧
  ∀ i j, d.blocked i j → d.left ≤ min i j ∧ max i j ≤ d.right ∧ (i+1=j ∨ j+1=i)
def mode (d : Data) (r : Bool) (k : ℕ) :=
  if k≤d.nInitial r then Kind.first else if d.eta r k-180-25<clear d then Kind.loop else Kind.regular
def dispatch (d : Data) (r : Bool) :=
  d.nInitial r+1≤d.total r ∧
  (∀ k, 2≤k → k≤d.total r → d.eta r k=d.eta r (k-1)+d.gap r k ∧
    (∃ m : ℕ, m≤8 ∧ d.gap r k=100+50*m) ∧ (mode d r k=.loop → 180≤d.gap r k)) ∧
  (∀ k, 1≤k → k≤d.nInitial r →
    d.earliest r k+180+25≤d.eta r k ∧
    (1<k → d.earliest r (k-1)+360+25≤d.eta r k) ∧
    d.eta r k ≤ d.earliest r (d.nInitial r)+500+180+25-((d.nInitial r-k+1:ℕ):ℝ)*100) ∧
  (∀ k j, 1≤k → k<j → j≤d.total r → mode d r k≠.regular → mode d r j≠.regular →
    d.eta r k-25 ≤ d.eta r j-25-180) ∧ mode d r (d.total r)=.regular
def rates (d : Data) := ∀ r o z, ∀ t : ℝ, 0 ≤ d.rate r o z t ∧
  (∀ m : ℤ, 60*m≤t → t<60*(m+1) → ∀ u : ℝ, 60*m≤u → u<60*(m+1) → d.rate r o z t=d.rate r o z u)
open Classical
def applicable (d : Data) (r : Bool) (o z : Station) (t : ℝ) :=
  if d.start≤t ∧ t<clear d ∧ ∃ i j, d.blocked i j ∧ min o.val z.val+1≤min i j ∧
    max i j≤max o.val z.val+1 then 0 else d.rate r o z t
def queueAt (d : Data) (r : Bool) (o z : Station) (prev backlog now : ℝ) :=
  backlog + ∫ t in prev..now, applicable d r o z t
def share (cap load mass : ℝ) := if mass=0 then 0 else min 1 ((cap-load)/mass)
theorem eventCapacity (D L : ℝ) (space : L≤D) (q : Station → ℝ)
    (ok : ∀ j, 0≤q j) (A : Finset Station) :
    let m := ∑ j ∈ A, q j
    let γ := share D L m
    (∀ j, 0≤q j-γ*q j ∧ q j-γ*q j≤q j) ∧ L+(∑ j ∈ A, γ*q j) ≤ D := by
  let m := ∑ j ∈ A, q j
  have nn : 0≤m := Finset.sum_nonneg fun j _ => ok j
  have f : 0≤share D L m ∧ share D L m≤1 ∧ share D L m*m≤D-L := by
    rcases nn.eq_or_lt with he|hp
    · rw [←he]
      simp [share,space]
    · rw [share,if_neg (ne_of_gt hp)]
      exact ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr space) hp.le),min_le_left _ _,
        (le_div_iff hp).mp (min_le_right _ _)⟩
  refine ⟨fun j => ⟨sub_nonneg.mpr (by nlinarith [mul_le_mul_of_nonneg_right f.2.1 (ok j)]),
    sub_le_self _ (mul_nonneg f.1 (ok j))⟩,?_⟩
  rw [←Finset.mul_sum]
  change L+share D L m*m ≤ D
  linarith [f.2.2]
#print axioms eventCapacity
end
end ODEvents
