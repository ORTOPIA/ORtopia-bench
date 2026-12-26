import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators
namespace Kitchen461
noncomputable section

/- One cook, one type, one vehicle, two orders A=false and B=true.
   General model, not the two-vehicle custom instances. Deterministic arrivals
   A at 1 and B at 2, cutoff 3, horizon 24, preparation=1, freshness=24,
   promise=0, capacity=2. Outbound 1, intercustomer 1, return 9.
   At 1 plan A alone. At 2 and at 3 plan (A,B) in one trip departing at 5.
   Nothing starts before 3 and nothing departs before cutoff. Thus every
   earlier array entry used in a sum is zero, both orders are still open,
   the truck is idle and no nonempty maximum in (4) was needed.
   Integral entries witness the real arrival and return intervals. -/
def release (i : Bool) : ℕ := if i then 2 else 1
def start (i : Bool) : ℕ := if i then 4 else 3
def arrive (i : Bool) : ℤ := if i then 7 else 6
def ret (t : ℕ) : ℤ := if t=5 then 16 else 5
def z (i : Bool) (t : ℕ) : ℤ := if t=start i then 1 else 0
def y (t : ℕ) : ℤ := if t=5 then 1 else 0
def q (i j : Bool) (t : ℕ) : ℤ := if i=false ∧ j=true ∧ t=5 then 1 else 0
-- b=false on the first order, true after both have arrived.
def active (b i : Bool) := i=false ∨ b=true
def sumOpen (b : Bool) (f : Bool → ℤ) : ℤ :=
  f false + if b then f true else 0
def load (b : Bool) (t : ℕ) := sumOpen b (fun _ => y t)
def edges (b : Bool) (t : ℕ) := if b then q false true t + q true false t else 0
def binary (x : ℤ) := x=0 ∨ x=1

-- A1, A2, A4, A5. Check both the grouped reading of A4 and the
-- unparenthesized duration addend for every binary value of its free bit.
def sums (i : Bool) : Prop :=
  (∑ t ∈ Finset.Icc (release i) 24, y t) = 1 ∧
  (∑ t ∈ Finset.Icc (release i) 24, z i t) = 1 ∧
  (∑ t ∈ Finset.Icc (1:ℕ) 24, ((t:ℤ)+1) * z i t) = start i + (1:ℤ) ∧
  (∑ t ∈ Finset.Icc (1:ℕ) 24, (t:ℤ) * y t) = 5 ∧
  (start i : ℤ)+1 ≤ 5 ∧
  (∀ w : ℤ, binary w → (∑ t ∈ Finset.Icc (1:ℕ) 24, (t:ℤ)*z i t) + w ≤ 5) ∧
  arrive i - ((start i:ℤ) + 1) ≤ 24

theorem singleUse (i : Bool) : sums i := by
  cases i <;> simp [sums,release,y,z,start,arrive,mul_ite,Finset.mem_Icc,binary]

-- A3, A6, A8-A12, A17-A21. For q the shared index is exactly the one
-- vehicle in this instance. Inactive A6/A11/A12 are retained.
def slots (b i j : Bool) (u t : ℕ) : Prop :=
  sumOpen b (fun e => z e t) ≤ 1 ∧
  (y t-1)*24 + arrive i + 9 ≤ ret t ∧
  load b t ≤ 2 ∧ load b t - 1 ≤ edges b t ∧
  2*q j i t ≤ y t + y t ∧
  (i ≠ j → (q i j t-1)*24 + 1 ≤ arrive j-arrive i) ∧
  (t:ℤ)*y t + 1 ≤ arrive i ∧
  binary (z i t) ∧ binary (y t) ∧ binary (q i j t) ∧
  (u:ℤ) ≤ arrive i ∧ arrive i ≤ 24 ∧ (u:ℤ) ≤ ret t ∧ ret t ≤ 24

theorem allSlots (b i j : Bool) (u t : ℕ) (hu : u ≤ 3) : slots b i j u t := by
  cases b <;> cases i <;> cases j <;> by_cases h : t=5
  all_goals
    simp [slots,sumOpen,load,edges,q,z,start,y,ret,arrive,binary,h] <;>
      (try split_ifs) <;> omega

-- A7 and A13 at every ordered pair of periods, including unused slots.
def timed (b i : Bool) (s t : ℕ) :=
  ret s ≤ (t:ℤ)*y t + 24*(1-y t) ∧
  sumOpen b (fun j => ((s:ℤ)+1)*z j s) ≤ 24+z i t*((t:ℤ)-24)
theorem timing (b i : Bool) (s t : ℕ) (hst : s < t) : timed b i s t := by
  constructor
  · by_cases h : t=5
    · subst t
      simp [y,ret,show s ≠ 5 by omega]
    · simp [ret,y,h] <;> split_ifs <;> omega
  · cases b <;> cases i <;> simp [sumOpen,z,start] <;> split_ifs <;> simp <;> omega

-- A14-A16. At the last decision no new arrival is inserted.
-- The selected carryover at u=3 preserves A's start at 3.
theorem locked (i : Bool) (t : ℕ) :
    (t ≤ release i → z i t=0 ∧ y t=0) ∧
    z i (start i)=1 ∧ (t < 3 → z i t=0 ∧ y t=0) := by
  cases i <;> simp [release,z,start,y] <;> intros <;> omega

def updated (b : Bool) (u : ℕ) :=
  (∀ i, active b i → sums i) ∧
  (∀ i j, active b i → active b j → ∀ t, u ≤ t → t ≤ 24 → slots b i j u t) ∧
  (∀ i, active b i → ∀ s t, u ≤ s → s < t → t ≤ 24 → timed b i s t) ∧
  (∀ i, active b i → (∀ t, t ≤ release i → z i t=0 ∧ y t=0) ∧ z i (start i)=1) ∧
  -- ordered compatible preparations, one trip, idle truck at u
  (∀ i, active b i → release i ≤ start i ∧ start i ≤ 24) ∧
  u ≤ 5 ∧ 5 ≤ (24:ℕ) ∧ y 5=1 ∧
  (b=true → start false + 1 ≤ start true ∧ q false true 5=1) ∧
  (∀ t, t < u → ∀ i, z i t=0 ∧ y t=0)
theorem lawful (b : Bool) (u : ℕ) (hu : u ≤ 3) : updated b u := by
  refine ⟨fun i _ => singleUse i, fun i j _ _ t _ _ => allSlots b i j u t hu,
    fun i _ s t _ h _ => timing b i s t h,
    fun i _ => ⟨fun t => (locked i t).1,(locked i 0).2.1⟩,
    ?_,by omega,by decide,by decide,?_,?_⟩
  · intro i _
    cases i <;> decide
  · intro _
    decide
  · intro t h i
    exact (locked i t).2.2 (by omega)

-- The printed recovery equality at reference.tex:222 is *not* an A8 cap.
-- Retain the whole selected-action rule per lines 117 and 319: a reported
-- trip at 5 must be recovered as a selected departure at 5.
def exactRecovery (b : Bool) (selected : ℕ → Prop) :=
  selected 5 ∧ ∀ t, selected t → load b t = 1
theorem separation :
    updated false 1 ∧ updated true 2 ∧ updated true 3 ∧
    (∃ s, exactRecovery false s) ∧
    ¬ ∃ s, exactRecovery true s := by
  refine ⟨lawful false 1 (by decide),lawful true 2 (by decide),
      lawful true 3 (by decide),⟨fun t => t=5,rfl,?_⟩,?_⟩
  · intro t h
    change t=5 at h
    subst t
    decide
  · rintro ⟨s,h,g⟩
    have bad := g 5 h
    norm_num [load,sumOpen,y] at bad
-- Independent consequence for the objective. With a faithful recovery
-- requiring exactly one order per selected departure, two orders and one
-- vehicle give two distinct unbundled trips. A12,A6,A7 then require
-- at least 10 between departures. Formula (2) omits initial travel.
def one (d o : ℝ) : ℝ := max 0 (d-o)
def bundleDelay := one 5 1 + one (5+1) 2
def separateDelay (d e : ℝ) := one d 1 + one e 2
def ordered (p q a r : ℝ) := p+1 ≤ a ∧ a+9 ≤ r ∧ r ≤ q
def singles (d e : ℝ) :=
  1 ≤ d ∧ 1 ≤ e ∧ (∃ a r, ordered d e a r ∨ ordered e d a r)
theorem delayGap :
   bundleDelay = 8 ∧
   (one 5 1 - 0)+(bundleDelay-one 5 1)+(bundleDelay-bundleDelay) = 8 ∧
   (∀ d e, singles d e → 9 ≤ separateDelay d e) := by
  refine ⟨by norm_num [bundleDelay,one],by norm_num [bundleDelay,one],?_⟩
  rintro d e ⟨hd,he,a,r,h⟩
  have h1 : d-1 ≤ one d 1 := le_max_right _ _
  have h2 : e-2 ≤ one e 2 := le_max_right _ _
  unfold separateDelay
  rcases h with ⟨h,g,i⟩ | ⟨h,g,i⟩ <;> linarith

-- A10 forces every shared arc to zero with at least two vehicles:
-- per-order unique departure bounds the sum of any two distinct vehicles'
-- bits by 1. Consequently A9 prevents multi-order departures there.
theorem sharedArc (q ia ib ja jb : ℤ) (h : binary q)
    (hi : ia+ib ≤ 1) (hj : ja+jb ≤ 1)
    (va : 2*q ≤ ia+ja) (vb : 2*q ≤ ib+jb) : q=0 := by
  unfold binary at h
  omega
theorem fleet {J : Type} (n : ℤ) (s : Finset J) (q : J → ℤ)
    (zero : ∀ i ∈ s, q i=0) (a9 : n-1 ≤ ∑ i ∈ s, q i) : n ≤ 1 := by
  rw [Finset.sum_eq_zero zero] at a9
  omega
/- A second independent discrepancy. One cook, one vehicle, only one
   order on each trip. A arrives 1, B arrives 3, cutoff 4, horizon 14.
   The retained start 2 of A is fixed by A16. A takes three periods.
   The appendix starts A13 at the current epoch (3 after B arrives).
   A13 cannot see the retained start 2 in pairs of slots from 3 on.
   All slots before 3 are 0 except the A16 bit. This is the actual
   history, not a rescheduling of an earlier period. All travel legs 1.
   New order B starts at 4, before A completes at 5. A completion and B
   completion are both at 5. The manuscript's busy row forbids the action.
   This example compares the printed rows, not a physical rule separately
   adding non-overlap for prior starts. -/
namespace Carry
def o (i : Bool) : ℕ := if i then 3 else 1
def s (i : Bool) : ℕ := if i then 4 else 2
def p (i : Bool) : ℤ := if i then 1 else 3
def d (i : Bool) : ℕ := if i then 9 else 6
def a (i : Bool) : ℤ := if i then 10 else 7
def r (t : ℕ) : ℤ := if t<6 then 6 else if t<9 then 8 else 11
def cook (i : Bool) (t : ℕ) : ℤ := if t=s i then 1 else 0
def ship (i : Bool) (t : ℕ) : ℤ := if t=d i then 1 else 0
def cnt (b : Bool) (t : ℕ) := sumOpen b (fun j => ship j t)

def totals (i : Bool) : Prop :=
   (∑ t ∈ Finset.Icc (o i) 14, ship i t) = 1 ∧
   (∑ t ∈ Finset.Icc (o i) 14, cook i t) = 1 ∧
   (∑ t ∈ Finset.Icc (1:ℕ) 14, ((t:ℤ)+p i)*cook i t) = 5 ∧
   (∑ t ∈ Finset.Icc (1:ℕ) 14, (t:ℤ)*ship i t) = (d i:ℤ) ∧
   5 ≤ d i ∧ a i-5 ≤ 14 ∧
   (∀ w, binary w → (∑ t ∈ Finset.Icc (1:ℕ) 14, (t:ℤ)*cook i t)+p i*w ≤ d i)
theorem totalsOK (i : Bool) : totals i := by
  cases i <;> simp [totals,o,d,s,cook,ship,a,p,mul_ite,Finset.mem_Icc,binary]

-- All q bits (including self-pairs) are zero; distinct pairs have travel 1.
def slot (b i j : Bool) (u t : ℕ) : Prop :=
  sumOpen b (fun e => cook e t) ≤ 1 ∧
  (ship i t-1)*14+a i+1 ≤ r t ∧
  cnt b t ≤ 1 ∧ cnt b t - 1 ≤ 0 ∧
  2*0 ≤ ship i t+ship j t ∧
  (i ≠ j → (0-1)*14 + 1 ≤ a j-a i) ∧
  (t:ℤ)*ship i t + 1 ≤ a i ∧
  binary (cook i t) ∧ binary (ship i t) ∧ binary 0 ∧
  (u:ℤ) ≤ a i ∧ a i ≤ 14 ∧ (u:ℤ) ≤ r t ∧ r t ≤ 14
theorem slotOK (b i j : Bool) (u t : ℕ) (hu : u ≤ 4) : slot b i j u t := by
  have h1 : sumOpen b (fun e => cook e t) ≤ 1 := by
    cases b <;> simp [sumOpen,cook,s] <;> split_ifs <;> omega
  have h2 : cnt b t ≤ 1 := by
    cases b <;> simp [cnt,sumOpen,ship,d] <;> split_ifs <;> omega
  have h3 (k : Bool) : binary (ship k t) := by simp [binary,ship]; omega
  have h4 : binary (cook i t) := by simp [binary,cook]; omega
  have h5 : (u:ℤ) ≤ r t ∧ r t ≤ 14 := by unfold r; split_ifs <;> omega
  refine ⟨h1,?_,h2,by omega,?_,?_,?_,h4,h3 i,Or.inl rfl,?_,?_,h5⟩
  · cases i <;> simp [a,r,ship,d] <;> split_ifs <;> norm_num <;> omega
  · have hi:=h3 i
    have hj:=h3 j
    unfold binary at hi hj
    omega
  · cases i <;> cases j <;> decide
  · cases i <;> simp [a,ship,d] <;> split_ifs <;> norm_num <;> omega
  · cases i <;> simp [a] <;> omega
  · cases i <;> decide

def orderedRows (b i : Bool) (v t : ℕ) :=
  r v ≤ (t:ℤ)*ship i t+14*(1-ship i t) ∧
  sumOpen b (fun j => ((v:ℤ)+p j)*cook j v) ≤ 14+cook i t*((t:ℤ)-14)
theorem orderedOK (b i : Bool) (v t : ℕ) (h : v<t)
    (e : b=true → 3 ≤ v) (hi : active b i) : orderedRows b i v t := by
  constructor
  · cases i <;> simp [r,ship,d] <;> split_ifs <;> simp <;> omega
  · cases b
    · have hf : i=false := by simpa [active] using hi
      subst i
      simp [sumOpen,cook,p,s] <;> split_ifs <;> simp <;> omega
    · have hv := e rfl
      cases i <;> simp [sumOpen,cook,p,s,show v ≠ 2 by omega] <;>
        split_ifs <;> simp <;> omega

def printedRows (b : Bool) (u : ℕ) :=
  (∀ i, active b i → totals i) ∧
  (∀ i j, active b i → active b j → ∀ t, u ≤ t → t ≤ 14 → slot b i j u t) ∧
  (∀ i, active b i → ∀ v t, u ≤ v → v<t → t ≤ 14 → orderedRows b i v t) ∧
  (∀ i, active b i → (∀ t, t ≤ o i → cook i t=0 ∧ ship i t=0) ∧
    cook i (s i)=1 ∧ cnt b (d i)=1 ∧ ship i (d i)=1) ∧
  (b=true → s false < s true ∧ d false < d true)
theorem rowsOK (b : Bool) (u : ℕ) (hu : u ≤ 4) (hb : b=true → 3 ≤ u) :
    printedRows b u := by
  refine ⟨fun i _ => totalsOK i, fun i j _ _ t _ _ => slotOK b i j u t hu,
    fun i hi v t hv h _ => orderedOK b i v t h (fun g => Nat.le_trans (hb g) hv) hi,
    ?_, fun _ => by decide⟩
  intro i hi
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    cases i <;> simp [o,cook,s,ship,d] at ht ⊢ <;> omega
  · cases i <;> decide
  · cases b <;> cases i <;> simp [active,cnt,sumOpen,d,ship] at hi ⊢
  · cases i <;> decide

def oneCookBusy := (s false:ℤ)+p false ≤ s true
theorem overlap :
    printedRows false 1 ∧ printedRows true 3 ∧ printedRows true 4 ∧
    cook false 2=1 ∧ cook true 4=1 ∧
    ¬oneCookBusy := by
  exact ⟨rowsOK false 1 (by decide) (by decide), rowsOK true 3 (by decide) (by decide),
    rowsOK true 4 (by decide) (by decide),by decide,by decide,by unfold oneCookBusy; decide⟩
end Carry

end
end Kitchen461

#print axioms Kitchen461.singleUse
#print axioms Kitchen461.allSlots
#print axioms Kitchen461.timing
#print axioms Kitchen461.locked
#print axioms Kitchen461.lawful
#print axioms Kitchen461.separation
#print axioms Kitchen461.delayGap
#print axioms Kitchen461.sharedArc
#print axioms Kitchen461.fleet
#print axioms Kitchen461.Carry.totalsOK
#print axioms Kitchen461.Carry.slotOK
#print axioms Kitchen461.Carry.orderedOK
#print axioms Kitchen461.Carry.rowsOK
#print axioms Kitchen461.Carry.overlap
