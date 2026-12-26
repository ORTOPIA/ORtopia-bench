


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

namespace Rail
noncomputable section
-- Normal events (r,j,i); simulated events (r,0,i). Travel order is the index.
abbrev Event (r : Bool) := Fin (count r) × Station
def referenceQueue (n : ℕ) (i j : Station) : ℝ := if n=0 then queue i j else 0
def referenceLoad (n : ℕ) (i j : Station) : ℝ := if n=0 then after i j else 0
def referenceShare (n : ℕ) (i : Station) := ODEvents.share 100 0
  (∑ j : Station, if i.val<j.val then referenceQueue n i j else 0)
def referenceOff (n : ℕ) (i j : Station) : ℝ := if i=j then 0 else if i.val=0 then 0 else
  referenceLoad n ⟨i.val-1,by omega⟩ j
theorem referenceRun (n : ℕ) (i j : Station) :
    referenceOff n i j=0 ∧
    (if i.val<j.val then referenceShare n i*referenceQueue n i j else 0)=referenceLoad n i j ∧
    referenceQueue n i j-referenceLoad n i j=referenceQueue (n+1) i j ∧
    referenceQueue (n+1) i j=0 ∧ (∑ z, referenceLoad n i z) ≤ 100 ∧
    (i.val=15 → referenceLoad n i j=0) := by
  cases n with
  | zero =>
    have f : referenceShare 0 i=ratio i := by
      simp only [referenceShare,referenceQueue,if_true,(passengers i).1,ODEvents.share,sub_zero,ratio]
    have bd : (∑ z,after i z) ≤ 100 := by
      rw [(passengers i).2.1]
      unfold boardable
      split <;> norm_num
    have b : referenceOff 0 i j = off i j := by simp [referenceOff,off,referenceLoad]
    refine ⟨b.trans (loads i j).1,?_,?_,?_,?_,?_⟩
    · simpa [f,referenceQueue,referenceLoad,after] using (loads i j).2.1
    · simp [referenceQueue,referenceLoad,after]
    · simp [referenceQueue]
    · simpa [referenceLoad] using bd
    · simpa [referenceLoad] using (loads i j).2.2.2.2
  | succ k => simp [referenceOff,referenceLoad,referenceQueue]
theorem adjacent (r : Bool) (j : ℕ) (h : j+1<count r) (i : Station) :
    normal r j i+100≤normal r (j+1) i ∧
    ∀ k, k<count r → normal r k i<normal r (j+1) i → normal r k i≤normal r j i := by
  refine ⟨(timely r).2.1 j (j+1) (by omega) h i,?_⟩
  intro k hk lt
  rcases lt_trichotomy k j with l|e|g
  · linarith [(timely r).2.1 k j l (by omega) i]
  · exact le_of_eq (by rw [e])
  · by_cases eq : k=j+1
    · rw [eq] at lt
      exact (lt_irrefl _ lt).elim
    · linarith [(timely r).2.1 (j+1) k (by omega) hk i]
-- Both services depart simultaneously. Handle false then true. Advance the
-- first vehicle to its terminal, with zero preparation time; it cannot jump FIFO.
def moved (a : Train) := if a=assigned false then actual false 15 else ready a
def location (a : Train) := if a=assigned false then place false 15 else stock a
theorem fifoAfter :
    location (assigned true)=place true 0 ∧ moved (assigned true) ≤ actual true 0 ∧
    ∀ a, location a=place true 0 → moved (assigned true) ≤ moved a := by
  refine ⟨by decide,by norm_num [moved,assigned,ready,actual],?_⟩
  intro a _
  have nn : 0 ≤ ready a := by unfold ready; split <;> norm_num
  rw [show moved (assigned true)=0 by norm_num [moved,assigned,ready],moved]
  split
  · norm_num [actual,show (15:Station).val=15 by decide]
  · exact nn
theorem entryConflict :
    (∀ r, entryPlan r) ∧ (∀ r, ¬ terminalStart r) ∧
    (∀ r, ∀ e : Event r, 0 ≤ normal r e.1 e.2 ∧
      ∀ j, referenceQueue (e.1.val+1) e.2 j=0 ∧ leftover e.2 j=0) ∧
    (∀ a, location a=place true 0 → moved (assigned true) ≤ moved a) ∧
    expense true + expense false = 44332 := by
  refine ⟨timely,noFinal,?_,fifoAfter.2.2,costWitness.2.2.2.1⟩
  intro r e
  exact ⟨((timely r).1 _ e.1.isLt e.2).1,fun j =>
    ⟨(referenceRun _ _ j).2.2.2.1,costWitness.2.2.1 _ _⟩⟩
#print axioms referenceRun
#print axioms adjacent
#print axioms fifoAfter
#print axioms entryConflict
end
end Rail

-- Private R24 check

namespace Rail
noncomputable section
-- Dispatch ranks are injective naturals. The cutoff quantifies by actual
-- travel direction and platform, not by the dispatching controller.
def sequence {S : Type} (depart : S → ℝ) (rank : S → ℕ) :=
  Function.Injective rank ∧ ∀ i j, depart i < depart j → rank i < rank j
def cutoff {E : Type} (dir : E → Bool) (station : E → Station)
    (time : E → ℝ) (last : Bool → Station → E) :=
  ∀ e, time e ≤ time (last (dir e) (station e))
def index (r : Bool) : ℕ := if r then 1 else 0
abbrev ActualEvent := Bool × Station
def eventTime (e : ActualEvent) := actual e.1 e.2
def confirmed (r : Bool) (i : Station) : ActualEvent := (r,i)
def chargeThrough (r : Bool) : ℝ :=
  ∑ i : Station, if actual r i≤eventTime (confirmed r i) then
    ∑ j : Station, ∫ _t in (0:ℝ)..actual r i, queue i j else 0
theorem atClosure :
    sequence (fun r => actual r 0) index ∧
    index false < index true ∧
    cutoff Prod.fst Prod.snd eventTime confirmed ∧
    (∀ r, chargeThrough r=19900) ∧
    (∀ r, ¬terminalStart r) := by
  have cut : cutoff Prod.fst Prod.snd eventTime confirmed := fun _ => le_rfl
  refine ⟨⟨?_,?_⟩,by decide,cut,?_,noFinal⟩
  · intro s t
    cases s <;> cases t <;> decide
  · intro s t lt
    exact False.elim (lt_irrefl (actual s 0) lt)
  · intro r
    have keepStation (i : Station) : actual r i≤eventTime (confirmed r i) := cut (r,i)
    simp only [chargeThrough,keepStation,if_true]
    exact area r
-- Any visit, even on a trip controlled in the opposite direction,
-- must precede the verified event at that platform.
theorem closeAtLast {E : Type} (dir : E → Bool) (station : E → Station)
    (time : E → ℝ) (last : Bool → Station → E)
    (labels : ∀ r i, dir (last r i)=r ∧ station (last r i)=i) :
    cutoff dir station time last ↔
    ∀ r i, IsGreatest {t | ∃ e, dir e=r ∧ station e=i ∧ time e=t} (time (last r i)) := by
  constructor
  · intro c r i
    refine ⟨⟨_,(labels r i).1,(labels r i).2,rfl⟩,?_⟩
    rintro _ ⟨e,rfl,rfl,rfl⟩
    exact c e
  · intro h e
    exact (h _ _).2 ⟨e,rfl,rfl,rfl⟩
#print axioms atClosure
#print axioms closeAtLast
end
end Rail

namespace Rail
open ODEvents
noncomputable section
-- There is one full-line recovery trip in each direction and no initial
-- return. In travel order, station 7 is the entrance to the blocked edge,
-- and station 8 is the opposite control station.
def restoration : Data where
  start := 0
  duration := 20000
  left := 8
  right := 9
  blocked := fun i j => (i=8 ∧ j=9) ∨ (i=9 ∧ j=8)
  nInitial := fun _ => 0
  earliest := fun _ _ => 0
  gap := fun _ _ => 200
  eta := fun r _ => actual r 8
  assigned := fun r _ => assigned r
  total := fun _ => 1
  rate := fun _ _ _ _ => 0
theorem inputGeometry :
    geometry restoration ∧ rates restoration ∧
    (∀ r, restoration.blocked (place r 7) (place r 8)) ∧
    (∀ r i j t, queueAt restoration r i j restoration.start (queue i j) t=queue i j) := by
  refine ⟨⟨by decide,by decide,by decide,by norm_num [restoration],?_,⟨8,9,Or.inl ⟨rfl,rfl⟩⟩,?_⟩,
    ?_,?_,?_⟩
  · intro i j
    simp only [restoration]
    omega
  · intro i j
    simp only [restoration]
    omega
  · simp [rates,restoration]
  · intro r
    cases r <;> unfold restoration place <;> decide
  · intro r i j t
    simp [queueAt,applicable,restoration]
theorem fullDeparture (r : Bool) :
    dispatch restoration r ∧
    (∀ k, 1≤k → k≤restoration.total r →
      mode restoration r k=.regular ∧ restoration.eta r k=actual r 8 ∧
      restoration.assigned r k=assigned r ∧ restoration.start≤actual r 0 ∧
      clear restoration≤actual r 7 ∧ actual r 0<clear restoration) := by
  have reg (k : ℕ) (h : 1≤k) : mode restoration r k=.regular := by
    have pos : ¬k≤0 := by omega
    norm_num [mode,restoration,pos,clear,actual,show (8:Station).val=8 by decide]
  refine ⟨⟨by change (0:ℕ)+1≤1; decide,?_,?_,?_,reg 1 le_rfl⟩,?_⟩
  · intro k a b
    change k≤1 at b
    omega
  · intro k a b
    change k≤0 at b
    omega
  · intro k j a b c
    change j≤1 at c
    omega
  · intro k a _
    refine ⟨reg k a,rfl,rfl,?_,?_,?_⟩ <;>
      norm_num [actual,clear,restoration,show (7:Station).val=7 by decide]
theorem jointRecovery :
    geometry restoration ∧ rates restoration ∧
    (∀ r, dispatch restoration r ∧ entryPlan r ∧
      restoration.assigned r 1=assigned r ∧ restoration.eta r 1=actual r 8 ∧
      clear restoration≤actual r 7 ∧ actual r 0<clear restoration) ∧
    sequence (fun r => actual r 0) index ∧
    restoration.assigned false 1 ≠ restoration.assigned true 1 ∧
    cutoff Prod.fst Prod.snd eventTime confirmed ∧
    (∀ i j, leftover i j=0) ∧
    expense true + expense false = 44332 ∧ (∀ r, ¬terminalStart r) := by
  refine ⟨inputGeometry.1,inputGeometry.2.1,?_,atClosure.1,costWitness.2.1,
    atClosure.2.2.1,costWitness.2.2.1,costWitness.2.2.2.1,noFinal⟩
  intro r
  obtain ⟨d,h⟩ := fullDeparture r
  obtain ⟨_,anchor,train,_,arrival,start⟩ := h 1 le_rfl le_rfl
  exact ⟨d,timely r,train,anchor,arrival,start⟩
-- A separate dispatch-only test exercises all four rows non-vacuously.
-- It is not substituted for the zero-return counterfactual above.
def turnTest : Data :=
  {restoration with
   nInitial := fun _ => 2
   total := fun _ => 4
   earliest := fun _ k => if k=1 then 19495 else 19695
   eta := fun _ k => 19500+200*(k:ℝ)}
theorem activeTurns (r : Bool) :
    dispatch turnTest r ∧ mode turnTest r 1=.first ∧ mode turnTest r 2=.first ∧
    mode turnTest r 3=.loop ∧ mode turnTest r 4=.regular := by
  refine ⟨⟨by change (2:ℕ)+1≤4; decide,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro k a b
    change k≤4 at b
    have eq : k=2 ∨ k=3 ∨ k=4 := by omega
    rcases eq with rfl|rfl|rfl <;>
      refine ⟨?_,⟨2,by decide,?_⟩,?_⟩ <;> norm_num [turnTest,restoration]
  · intro k a b
    change k≤2 at b
    have eq : k=1 ∨ k=2 := by omega
    rcases eq with rfl|rfl <;> norm_num [turnTest,restoration]
  · intro k j a b _ _ _
    have e : (k:ℝ)+1≤j := by exact_mod_cast Nat.succ_le_of_lt b
    simp only [turnTest]
    linarith
  all_goals norm_num [mode,clear,turnTest,restoration]
#print axioms inputGeometry
#print axioms fullDeparture
#print axioms jointRecovery
#print axioms activeTurns
end
end Rail


namespace Archived92
noncomputable section
-- Direction false runs 15,14,...,0; true runs 0,1,...,15 (zero based).
abbrev Station := Fin 16
def entryIndex (r : Bool) : ℕ := if r then 9 else 5
def prefixLength (r : Bool) : ℕ := entryIndex r + 1
def stops (r : Bool) (i : ℕ) := if r then i else 15-i
def N (r : Bool) : ℕ := if r then 180 else 171
def runSecs (r : Bool) : ℕ := if r then 5 else 25
def clock (r : Bool) (i : ℕ) := 20090 + (runSecs r+25)*i
def grid (r : Bool) (j : Fin (N r)) (i : ℕ) : ℕ :=
  clock r i - 100*(N r - 1 - j.val)
def eta (r : Bool) := clock r (prefixLength r)
def finalTrain (r : Bool) : Fin (N r) :=
  ⟨N r-1, by cases r <;> decide⟩
def inClosure (a b : ℕ) := (a=9 ∧ b=10) ∨ (a=10 ∧ b=9)
theorem positions (r : Bool) (k : ℕ) (h : k < 15) :
    inClosure (stops r k) (stops r (k+1)) ↔ k = entryIndex r := by
  cases r <;> simp [stops,inClosure,entryIndex] <;> omega
theorem headways (r : Bool) (j : Fin (N r)) (i : ℕ) :
    0 < grid r j i ∧ grid r j 0 < 20130 ∧
    grid r j (i+1) = grid r j i + runSecs r + 25 ∧
    (∀ k : Fin (N r), j.val < k.val → grid r j i + 100 ≤ grid r k i) := by
  have h := j.isLt
  constructor
  · cases r <;> norm_num [grid,clock,N,runSecs] at * <;> omega
  constructor
  · cases r <;> norm_num [grid,clock,N,runSecs] at * <;> omega
  constructor
  · cases r <;> norm_num [grid,clock,N,runSecs,Nat.mul_add] at * <;> omega
  intro k hk
  have h' := k.isLt
  cases r <;> norm_num [grid,clock,N,runSecs] at * <;> omega
-- The only positive OD demand arrives uniformly in minute [20040,20100).
-- It travels one arc, wholly on the unblocked side in each direction.
def passengers (i : ℕ) := if i = 1 then 6 else 0
def left (i : ℕ) := passengers i - min 100 (passengers i)
def onboard (i : ℕ) := min 100 (passengers i)
def exiting (i : ℕ) := if i = 0 then 0 else onboard (i-1)
theorem carried (r : Bool) :
    ¬ inClosure (stops r 1) (stops r 2) ∧
    20100 ≤ clock r 1 ∧
    (∀ j : Fin (N r), j ≠ finalTrain r → grid r j 1 ≤ 20040) ∧
    (∀ i, left i = 0 ∧ onboard i ≤ 100 ∧ exiting (i+1) = onboard i) ∧
    onboard 15 = 0 ∧ exiting 2 = 6 := by
  refine ⟨by cases r <;> norm_num [inClosure,stops],by cases r <;> decide,?_,?_,by decide,by decide⟩
  · intro j hj
    have h : j.val ≠ N r-1 := fun e => hj (Fin.ext e)
    have hn := j.isLt
    cases r <;> simp [grid,clock,runSecs] <;> omega
  · intro i
    by_cases hi : i=1 <;> simp [left,passengers,onboard,exiting,hi]
def waitSeconds (r : Bool) : ℝ :=
  (∫ t in (0:ℝ)..60, t/10) + (∫ _t in (20100:ℝ)..(clock r 1:ℝ), (6:ℝ))
theorem area (r : Bool) : waitSeconds r = if r then 300 else 420 := by
  unfold waitSeconds
  rw [intervalIntegral.integral_div,integral_id,intervalIntegral.integral_const]
  cases r <;> norm_num [clock,runSecs,smul_eq_mul]
def energy (r : Bool) : ℝ :=
  ∑ i : Fin 15, 10 * (100+(onboard i.val:ℝ)/10)
def other (r : Bool) : ℝ := 15*(500+(runSecs r:ℝ)+25)
def expense (r : Bool) := waitSeconds r + energy r + other r
theorem exactCost : expense false + expense true = 46932 := by
  have h (r : Bool) : energy r = 15006 := by
    have he (i : Fin 15) : 10 * (100+(onboard i.val:ℝ)/10) =
        (1000:ℝ) + if i=(1:Fin 15) then 6 else 0 := by
      by_cases hx : i=(1:Fin 15)
      · subst i; norm_num [onboard,passengers]
      · have hn : i.val ≠ 1 := fun e => hx (Fin.ext e)
        norm_num [onboard,passengers,hx,hn]
    simp_rw [energy,he]
    norm_num [Finset.sum_add_distrib]
  norm_num [expense,h,area,other,runSecs]
-- A real certificate for the two trips, not an optimality assumption.
def checkerTrip (r : Bool) :=
   20040 ≤ clock r 0 ∧
   eta r = 19940+450 ∧ 20130 ≤ eta r-180-25 ∧
   (∀ k, k<15 → inClosure (stops r k) (stops r (k+1)) → 20130 ≤ clock r k) ∧
   (∀ k, clock r (k+1) = clock r k + runSecs r + 25) ∧
   (∀ i : Station, clock r i.val = grid r (finalTrain r) i.val ∧ left i.val = 0)
theorem accepted (r : Bool) : checkerTrip r := by
  refine ⟨by cases r <;> decide,by cases r <;> decide,by cases r <;> decide,?_,?_,?_⟩
  · intro k hk e
    rw [(positions r k hk).mp e]
    cases r <;> decide
  · intro k
    simp [clock,Nat.mul_add]
    omega
  · intro i
    exact ⟨by simp [grid,finalTrain],((carried r).2.2.2.1 i.val).1⟩
-- Every manuscript solution must supply this final trip, regardless of its prefix.
def lastRow (r : Bool) (time : Station → ℝ) :=
  20130 ≤ time 0 ∧ ∃ j : Fin (N r), ∀ i, time i = (grid r j i.val:ℝ)
theorem impossible (r : Bool) : ¬∃ t, lastRow r t := by
  rintro ⟨t,h,j,he⟩
  have bad : (grid r j (0:Station).val:ℝ) < 20130 := by
    exact_mod_cast (headways r j (0:Station).val).2.1
  rw [he] at h
  exact bad.not_le h
theorem separation :
    (∀ r, checkerTrip r) ∧ expense false + expense true = 46932 ∧
    (∀ r, ¬ ∃ t, lastRow r t) ∧ 47 = 24+23 ∧
    (∀ r, exiting 2 = 6 ∧ (if r then 0 else 15 : ℕ) = stops r 0) := by
  exact ⟨accepted,exactCost,impossible,rfl,fun r =>
    ⟨(carried r).2.2.2.2.2,by cases r <;> decide⟩⟩
#print axioms positions
#print axioms headways
#print axioms carried
#print axioms area
#print axioms exactCost
#print axioms accepted
#print axioms impossible
#print axioms separation
end
end Archived92

namespace Archived92
-- Exact observations from the two original schedules. Times are in seconds.
structure Record where
  job : ℕ
  origin : ℕ
  entry : ℕ
  anchor : ℕ
deriving DecidableEq
def m : List Record := [⟨55,10563,11753,11950⟩,⟨59,10923,11809,12000⟩]
def s : List Record := m ++ [⟨61,11023,11909,12100⟩]
def clears (z : Record) : Prop :=
    6300 ≤ z.origin ∧ z.origin < z.entry ∧ z.entry ≤ z.anchor ∧
    6300 + 5400 ≤ z.entry ∧ 6300 + 5400 ≤ z.anchor - 180 - 25
def early (z : Record) := z.origin < 6300 + 5400
theorem recorded :
    s.length = 3 ∧ m.length = 2 ∧
    (∀ z ∈ s, clears z ∧ early z) ∧ (∀ z ∈ m, clears z ∧ early z) := by
  norm_num [s,m,clears,early]
theorem excludesEveryEncoding (z : Record) (hz : z ∈ s ∨ z ∈ m)
    {Trip : Type} (trips : Set Trip) (full : Trip → Prop) (starts : Trip → ℝ)
    (startRule : ∀ j ∈ trips, full j → 6300+5400 ≤ starts j) :
    ¬∃ j ∈ trips, full j ∧ starts j = (z.origin : ℝ) := by
  have he : early z := hz.elim (fun h => (recorded.2.2.1 z h).2)
    (fun h => (recorded.2.2.2 z h).2)
  rintro ⟨j,hj,hf,eq⟩
  have ht := startRule j hj hf
  rw [eq] at ht
  unfold early at he
  have lt : (z.origin:ℝ) < 6300+5400 := by exact_mod_cast he
  exact lt.not_le ht

-- In the constructed instance all other regular final-trip choices fail too.
-- Any labeling of the final train has to agree at the origin with some
-- archived service. Neither the number nor the coding of earlier trips matters.
theorem noReformulation {Plan : Type} (valid : Plan → Prop)
    (depart : Plan → Bool → ℝ)
    (starts : ∀ p, valid p → ∀ r, 20040 + 90 ≤ depart p r)
    (finalRow : ∀ p, valid p → ∀ r, ∃ j : Fin (N r), depart p r = (grid r j 0:ℝ)) :
    (∀ r, checkerTrip r) ∧ expense false + expense true = 46932 ∧ ¬∃ p, valid p := by
  refine ⟨accepted,exactCost,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨j,e⟩ := finalRow p hp true
  have ht := starts p hp true
  have lt : (grid true j 0:ℝ) < 20130 := by exact_mod_cast (headways true j 0).2.1
  rw [e] at ht
  linarith
#print axioms recorded
#print axioms excludesEveryEncoding
#print axioms noReformulation
end Archived92
