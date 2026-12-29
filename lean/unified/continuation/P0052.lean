import Submission
import WholeReference
import PlanGraph
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section
open scoped BigOperators

namespace BusComparison

open WholeReference

variable {p : Parameter}

def realBit (v : Bool) : ℝ := if v then 1 else 0

def realFleet (d : Input p) (r : R p) : ℝ :=
  ∑ b : B p, if d.route b = r then (1 : ℝ) else 0

def realCapacity (d : Input p) (x : Plan p) (r : R p) : ℝ :=
  ∑ e, d.batterySize e * realBit (x.battery r e)

def realEligible (d : Input p) (t : T p) : ℝ :=
  ∑ r : R p, if d.serves r t then realFleet d r else 0

def realRating (d : Input p) (x : Plan p) (t : T p) : ℝ :=
  ∑ c, d.powerRating c * realBit (x.install t c)

def terminalSum (d : Input p) (t : T p)
    (f : (b : B p) → H p b → ℝ) : ℝ :=
  ∑ b : B p, ∑ h : H p b, if d.terminal b h = t then f b h else 0

def realLoss (d : Input p) (b : B p) (h : H p b) : ℝ :=
  d.meanUse b h + min 1 (d.uncertainty (d.route b)) * d.deviation b h

theorem realBit_nonneg (v : Bool) : 0 ≤ realBit v := by
  cases v <;> simp [realBit]

theorem capacity_nonneg (d : Input p) (x : Plan p)
    (hs : ∀ e, 0 ≤ d.batterySize e) (r : R p) :
    0 ≤ realCapacity d x r := by
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hs e) (realBit_nonneg _))

theorem fold_bound {n : ℕ} (f : Fin n → ℝ) (a u : ℝ) :
    (List.ofFn f).foldl max a ≤ u ↔ a ≤ u ∧ ∀ i, f i ≤ u := by
  induction n generalizing a with
  | zero =>
    simp
  | succ n ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, max_le_iff]
    constructor
    · rintro ⟨⟨ha, hz⟩, hs⟩
      refine ⟨ha, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hz
      | succ j => exact hs j
    · rintro ⟨ha, hf⟩
      exact ⟨⟨ha, hf 0⟩, fun j => hf j.succ⟩

theorem rating_max {n : ℕ} (f : Fin n → ℝ) (hn : 0 < n)
    (hf : ∀ i, 0 ≤ f i) :
    sSup (Set.range f) = (List.ofFn f).foldl max 0 := by
  let m := (List.ofFn f).foldl max 0
  have hm : ∀ i, f i ≤ m :=
    ((fold_bound f 0 m).mp (le_refl m)).2
  have hb : BddAbove (Set.range f) := by
    refine ⟨m, ?_⟩
    rintro y ⟨i, rfl⟩
    exact hm i
  have hu (i : Fin n) : f i ≤ sSup (Set.range f) :=
    le_csSup hb ⟨i, rfl⟩
  apply le_antisymm
  · apply csSup_le
    · exact ⟨f ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
    · rintro y ⟨i, rfl⟩
      exact hm i
  · exact (fold_bound f 0 _).mpr
      ⟨(hf ⟨0, hn⟩).trans (hu ⟨0, hn⟩), hu⟩

theorem sum_two_bits (f : Bool → ℝ) :
    (∑ q : Bool, f q) = f true + f false := by
  have h : (Finset.univ : Finset Bool) = {true, false} := by
    ext q
    cases q <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_singleton]

def partSum {n : ℕ} (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then f i else 0

theorem part_step {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    partSum f (i.val + 1) = partSum f i.val + f i := by
  unfold partSum
  calc
    _ = ∑ j : Fin n,
        ((if j.val < i.val then f j else 0) +
          (if j = i then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp
      · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
        have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp only [he, if_neg h, add_zero]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

theorem part_all {n : ℕ} (f : Fin n → ℝ) :
    partSum f n = ∑ i, f i := by
  unfold partSum
  apply Finset.sum_congr rfl
  intro i _
  exact if_pos i.isLt

def portion {n : ℕ} (f : Fin n → ℝ) (a U : ℝ) (i : Fin n) : ℝ :=
  min (a + partSum f (i.val + 1)) U - min (a + partSum f i.val) U

theorem clip_add (c U t : ℝ) (ht : 0 ≤ t) :
    min (min c U + t) U = min (c + t) U := by
  rcases le_total c U with h | h
  · rw [min_eq_left h]
  · have h₁ : U ≤ U + t := le_add_of_nonneg_right ht
    have h₂ : U ≤ c + t := h.trans (le_add_of_nonneg_right ht)
    rw [min_eq_right h, min_eq_right h₁, min_eq_right h₂]

theorem portion_spec {n : ℕ} (f : Fin n → ℝ) (a U : ℝ)
    (ha : a ≤ U) (hf : ∀ i, 0 ≤ f i) :
    (a + ∑ i, portion f a U i) = min (a + ∑ i, f i) U ∧
    ∀ i : Fin n,
      portion f a U i =
        min ((a + partSum (portion f a U) i.val) + f i) U -
          (a + partSum (portion f a U) i.val) ∧
      0 ≤ portion f a U i ∧
      portion f a U i ≤ f i ∧
      a + (∑ j : Fin n, if j.val ≤ i.val then portion f a U j else 0) ≤ U := by
  have hp (k : ℕ) (hk : k ≤ n) :
      a + partSum (portion f a U) k = min (a + partSum f k) U := by
    induction k with
    | zero =>
      simp [partSum, min_eq_left ha]
    | succ k ih =>
      have hs := part_step (portion f a U) (⟨k, hk⟩ : Fin n)
      change partSum (portion f a U) (k + 1) =
        partSum (portion f a U) k + portion f a U ⟨k, hk⟩ at hs
      rw [hs, ← add_assoc, ih (Nat.le_of_succ_le hk)]
      change min (a + partSum f k) U +
        (min (a + partSum f (k + 1)) U - min (a + partSum f k) U) =
        min (a + partSum f (k + 1)) U
      ring
  constructor
  · have h := hp n (le_refl _)
    rw [part_all (portion f a U), part_all f] at h
    exact h
  · intro i
    have hi : i.val ≤ n := Nat.le_of_lt i.isLt
    have hpre : a + partSum (portion f a U) i.val ≤ U :=
      (hp i.val hi).le.trans (min_le_right _ _)
    have hr : portion f a U i =
        min ((a + partSum (portion f a U) i.val) + f i) U -
          (a + partSum (portion f a U) i.val) := by
      rw [hp i.val hi, clip_add _ _ _ (hf i)]
      unfold portion
      rw [part_step f i, ← add_assoc]
    refine ⟨hr, ?_, ?_, ?_⟩
    · rw [hr]
      exact sub_nonneg.mpr (le_min (le_add_of_nonneg_right (hf i)) hpre)
    · rw [hr, sub_le_iff_le_add, add_comm (f i)]
      exact min_le_left _ _
    · have hlim : a + partSum (portion f a U) (i.val + 1) ≤ U :=
        (hp (i.val + 1) i.isLt).le.trans (min_le_right _ _)
      simpa only [partSum, Nat.lt_succ_iff] using hlim

def busState {n : ℕ} (U : ℝ) (u g : Fin n → ℝ) : ℕ → ℝ
  | 0 => U
  | k + 1 =>
    if hk : k < n then
      min (busState U u g k - u ⟨k, hk⟩ + g ⟨k, hk⟩) U
    else U

theorem path_spec {n : ℕ} (U : ℝ) (u l g A D : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ l i)
    (hfirst : ∀ i, i.val = 0 → A i = U - l i)
    (hprev : ∀ i j, j.val + 1 = i.val → A i = D j - l i)
    (hdep : ∀ i, D i = A i + g i)
    (hmax : ∀ i, D i ≤ U) :
    ∃ a z : Fin n → ℝ, ∀ i : Fin n,
      (i.val = 0 → a i = U - u i) ∧
      (∀ j : Fin n, j.val + 1 = i.val → a i = z j - u i) ∧
      z i = min (a i + g i) U ∧
      A i ≤ a i ∧ D i ≤ z i ∧ a i ≤ U ∧ z i ≤ U := by
  have advance (i : Fin n) :
      busState U u g (i.val + 1) =
        min (busState U u g i.val - u i + g i) U := by
    rw [busState, dif_pos i.isLt]
  have under (k : ℕ) (hk : k ≤ n) : busState U u g k ≤ U := by
    cases k with
    | zero => simp [busState]
    | succ k =>
      exact (advance ⟨k, hk⟩).le.trans (min_le_right _ _)
  have dom (k : ℕ) (hk : k < n) :
      A ⟨k, hk⟩ ≤ busState U u g k - u ⟨k, hk⟩ := by
    induction k with
    | zero =>
      rw [hfirst ⟨0, hk⟩ rfl, busState]
      exact sub_le_sub (le_refl _) (hu _).2
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_lt hk
      let j : Fin n := ⟨k, hkn⟩
      have hD : D j ≤ busState U u g (k + 1) := by
        have he : busState U u g (k + 1) =
            min (busState U u g k - u j + g j) U := advance j
        rw [he]
        refine le_min ?_ (hmax j)
        rw [hdep j]
        exact add_le_add (ih hkn) (le_refl _)
      rw [hprev ⟨k + 1, hk⟩ j rfl]
      exact sub_le_sub hD (hu _).2
  refine ⟨fun i => busState U u g i.val - u i,
    fun i => min (busState U u g i.val - u i + g i) U, ?_⟩
  intro i
  have hA : A i ≤ busState U u g i.val - u i := dom i.val i.isLt
  refine ⟨?_, ?_, rfl, hA, ?_, ?_, min_le_right _ _⟩
  · intro hi
    change busState U u g i.val - u i = U - u i
    rw [hi, busState]
  · intro j hj
    change busState U u g i.val - u i =
      min (busState U u g j.val - u j + g j) U - u i
    rw [← hj, advance j]
  · refine le_min ?_ (hmax i)
    rw [hdep i]
    exact add_le_add hA (le_refl _)
  · exact (sub_le_self _ (hu i).1).trans (under i.val (Nat.le_of_lt i.isLt))

open Classical
attribute [local instance] Classical.propDecidable

def natBit (v : Bool) : ℕ := if v = true then 1 else 0

def natFleet (d : Input p) (r : R p) : ℕ :=
  ∑ b : B p, if d.route b = r then (1 : ℕ) else 0

def natEligible (d : Input p) (t : T p) : ℕ :=
  ∑ r : R p, if d.serves r t = true then natFleet d r else 0

def candCapacity (d : Input p) (x : Plan p) (r : R p) : ℝ :=
  ∑ e, (natBit (x.battery r e) : ℝ) * d.batterySize e

def candRating (d : Input p) (x : Plan p) (t : T p) : ℝ :=
  ∑ c, (natBit (x.install t c) : ℝ) * d.powerRating c

def limitHi (d : Input p) (x : Plan p) (b : B p) : ℝ :=
  d.upperSOC * candCapacity d x (d.route b)

def limitLo (d : Input p) (x : Plan p) (b : B p) : ℝ :=
  d.lowerSOC * candCapacity d x (d.route b)

def candLoss (d : Input p) (b : B p) (h : H p b) : ℝ :=
  d.meanUse b h + d.deviation b h * min 1 (d.uncertainty (d.route b))

def gain (d : Input p) (x : Plan p) (b : B p) (h : H p b) (w : W p) : ℝ :=
  if d.overlap b h w > 0 then x.power b h w * d.overlap b h w else 0

def busy (d : Input p) (x : Plan p) (t : T p) (w : W p) : ℕ :=
  ∑ b : B p, ∑ h : H p b,
    if d.terminal b h = t ∧ d.overlap b h w > 0 then natBit (x.used b h w) else 0

def terminalPower (d : Input p) (x : Plan p) (t : T p) (w : W p) : ℝ :=
  ∑ b : B p, ∑ h : H p b,
    if d.terminal b h = t ∧ d.overlap b h w > 0 then x.power b h w else 0

def terminalEnergy (d : Input p) (x : Plan p) (t : T p) (w : W p) : ℝ :=
  ∑ b : B p, ∑ h : H p b,
    if d.terminal b h = t ∧ d.overlap b h w > 0 then
      x.power b h w * d.overlap b h w else 0

def Idle (d : Input p) (x : Plan p) : Prop :=
  ∀ b h w, ¬ d.overlap b h w > 0 →
    x.power b h w = 0 ∧ x.used b h w = false

def BaseOK (d : Input p) (x : Plan p) : Prop :=
  (∀ r, (∑ e, natBit (x.battery r e)) = 1) ∧
  (∀ t, (∑ c, natBit (x.install t c)) ≤ 1) ∧
  (∀ t c, x.count t c ≤ natEligible d t * natBit (x.install t c)) ∧
  (∀ b h w,
    (¬ d.overlap b h w > 0 → x.power b h w = 0 ∧ natBit (x.used b h w) = 0) ∧
    0 ≤ x.power b h w ∧
    x.power b h w ≤ sSup (Set.range d.powerRating) * (natBit (x.used b h w) : ℝ) ∧
    x.power b h w ≤ candRating d x (d.terminal b h) ∧
    natBit (x.used b h w) ≤ (∑ c, natBit (x.install (d.terminal b h) c)) ∧
    natBit (x.used b h w) ≤ natBit (x.event b h)) ∧
  (∀ b h,
    natBit (x.event b h) ≤ (∑ w, natBit (x.used b h w)) ∧
    natBit (x.event b h) ≤ (∑ c, natBit (x.install (d.terminal b h) c))) ∧
  (∀ b h,
    (h.val = 0 → x.arrival b h = limitHi d x b - candLoss d b h) ∧
    (∀ j : H p b, j.val + 1 = h.val →
      x.arrival b h = x.departure b j - candLoss d b h) ∧
    x.departure b h = x.arrival b h + ∑ w, gain d x b h w ∧
    limitLo d x b ≤ x.arrival b h ∧ x.arrival b h ≤ limitHi d x b ∧
    limitLo d x b ≤ x.departure b h ∧ x.departure b h ≤ limitHi d x b) ∧
  (∀ t w,
    busy d x t w ≤ (∑ c, x.count t c) ∧
    terminalPower d x t w ≤ (∑ c, d.powerRating c * (x.count t c : ℝ))) ∧
  (∀ t, 0 ≤ x.peakDemand t true ∧ 0 ≤ x.peakDemand t false) ∧
  (∀ t w, terminalEnergy d x t w / d.duration ≤ x.peakDemand t (d.peak w))

theorem cast_bit (v : Bool) : (natBit v : ℝ) = realBit v := by
  cases v <;> simp [natBit, realBit]

theorem bit_zero (v : Bool) : natBit v = 0 ↔ v = false := by
  cases v <;> simp [natBit]

theorem nat_le_real (m n : ℕ) : m ≤ n ↔ (m : ℝ) ≤ (n : ℝ) := by
  norm_cast

theorem nat_one_real (m : ℕ) : m = 1 ↔ (m : ℝ) = 1 := by
  norm_cast

theorem cast_fleet (d : Input p) (r : R p) :
    (natFleet d r : ℝ) = realFleet d r := by
  unfold natFleet realFleet
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : d.route b = r <;> simp [h]

theorem cast_eligible (d : Input p) (t : T p) :
    (natEligible d t : ℝ) = realEligible d t := by
  unfold natEligible realEligible
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : d.serves r t = true
  · simp [h, cast_fleet]
  · simp [h]

theorem capacity_eq (d : Input p) (x : Plan p) (r : R p) :
    candCapacity d x r = realCapacity d x r := by
  unfold candCapacity realCapacity
  apply Finset.sum_congr rfl
  intro e _
  rw [cast_bit, mul_comm]

theorem rating_eq (d : Input p) (x : Plan p) (t : T p) :
    candRating d x t = realRating d x t := by
  unfold candRating realRating
  apply Finset.sum_congr rfl
  intro c _
  rw [cast_bit, mul_comm]

theorem loss_eq (d : Input p) (b : B p) (h : H p b) :
    candLoss d b h = realLoss d b h := by
  unfold candLoss realLoss
  rw [mul_comm (d.deviation b h)]

theorem gain_eq (d : Input p) (x : Plan p) (hz : Idle d x)
    (b : B p) (h : H p b) (w : W p) :
    gain d x b h w = d.overlap b h w * x.power b h w := by
  unfold gain
  by_cases hw : d.overlap b h w > 0
  · rw [if_pos hw, mul_comm]
  · rw [if_neg hw, (hz b h w hw).1, mul_zero]

theorem busy_eq (d : Input p) (x : Plan p) (hz : Idle d x)
    (t : T p) (w : W p) :
    (busy d x t w : ℝ) =
      terminalSum d t (fun b h => realBit (x.used b h w)) := by
  unfold busy terminalSum
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases ht : d.terminal b h = t
  · by_cases hw : d.overlap b h w > 0
    · simp [ht, hw, cast_bit]
    · simp [ht, hw, (hz b h w hw).2, realBit]
  · simp [ht]

theorem terminal_power_eq (d : Input p) (x : Plan p) (hz : Idle d x)
    (t : T p) (w : W p) :
    terminalPower d x t w =
      terminalSum d t (fun b h => x.power b h w) := by
  unfold terminalPower terminalSum
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro h _
  by_cases ht : d.terminal b h = t
  · by_cases hw : d.overlap b h w > 0
    · simp [ht, hw]
    · simp [ht, hw, (hz b h w hw).1]
  · simp [ht]

theorem terminal_energy_eq (d : Input p) (x : Plan p) (hz : Idle d x)
    (t : T p) (w : W p) :
    terminalEnergy d x t w =
      terminalSum d t (fun b h => d.overlap b h w * x.power b h w) := by
  unfold terminalEnergy terminalSum
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro h _
  by_cases ht : d.terminal b h = t
  · by_cases hw : d.overlap b h w > 0
    · simp [ht, hw, mul_comm]
    · simp [ht, hw, (hz b h w hw).1]
  · simp [ht]

theorem idle_base (d : Input p) (x : Plan p) (hx : BaseOK d x) :
    Idle d x := by
  intro b h w hw
  have hv := (hx.2.2.2.1 b h w).1 hw
  exact ⟨hv.1, (bit_zero _).mp hv.2⟩

theorem idle_model (d : Input p) (x : Plan p)
    (hd : (model p).accepts d) (hx : (model p).feasible d x) :
    Idle d x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hb⟩ := hd
  intro b h w hw
  have ho : d.overlap b h w = 0 :=
    le_antisymm (le_of_not_gt hw) (((hb b).2 h).2.2.2 w).1
  have hc := (hx.2.2.1 b h).2.2.2.2.2.2.2.2.2.2.2 w
  have hu := hc.1 ho
  refine ⟨le_antisymm ?_ hc.2.1, hu⟩
  have hp := hc.2.2.1
  change x.power b h w ≤
    (List.ofFn d.powerRating).foldl max 0 * realBit (x.used b h w) at hp
  rw [hu] at hp
  simpa [realBit] using hp

-- Casting counts and removing inactive cells preserves the public feasibility constraints.
theorem base_iff_model (d : Input p) (x : Plan p)
    (hd : (model p).accepts d) :
    BaseOK d x ↔ (model p).feasible d x := by
  have hg := idle_model d x hd
  obtain ⟨hn, _, _, hlo, _, _, _, he, hc, _, hb⟩ := hd
  have hm := rating_max d.powerRating hn (fun c => (hc c).2)
  have hl (b : B p) : 0 ≤ d.lowerSOC * realCapacity d x (d.route b) :=
    mul_nonneg hlo (capacity_nonneg d x (fun e => (he e).2) _)
  have align (hz : Idle d x) :
      BaseOK d x ↔ (model p).feasible d x := by
    simp only [BaseOK, nat_le_real, nat_one_real, bit_zero,
      Nat.cast_mul, Nat.cast_sum, Nat.cast_one, cast_bit, cast_eligible,
      limitHi, limitLo, capacity_eq, rating_eq, loss_eq, hm,
      gain_eq d x hz, busy_eq d x hz, terminal_power_eq d x hz,
      terminal_energy_eq d x hz]
    constructor
    · rintro ⟨hbat, hins, hcnt, hcell, hev, hsoc, hterm, hpeak, hdem⟩
      refine ⟨hbat, ?_, ?_, ?_⟩
      · intro t
        refine ⟨hins t, ?_, hcnt t⟩
        intro q
        cases q with
        | false => exact (hpeak t).2
        | true => exact (hpeak t).1
      · intro b h
        obtain ⟨hfirst, hprev, hdep, ha, hau, hdlo, hdu⟩ := hsoc b h
        refine ⟨hfirst, hprev, (hl b).trans ha, (hl b).trans hdlo,
          ha, hau, hdlo, hdu, hdep, (hev b h).1, (hev b h).2, ?_⟩
        intro w
        obtain ⟨_, hp, hmax, hr, hi, hu⟩ := hcell b h w
        refine ⟨?_, hp, hmax, hr, hi, hu⟩
        intro hw
        exact (hz b h w (not_lt_of_ge hw.le)).2
      · intro t w
        exact ⟨(hterm t w).1, (hterm t w).2, hdem t w⟩
    · rintro ⟨hbat, ht, hleg, hterm⟩
      refine ⟨hbat, fun t => (ht t).1, fun t => (ht t).2.2,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b h w
        have hw := (hleg b h).2.2.2.2.2.2.2.2.2.2.2 w
        exact ⟨hz b h w, hw.2⟩
      · intro b h
        have hv := (hleg b h).2.2.2.2.2.2.2.2.2
        exact ⟨hv.1, hv.2.1⟩
      · intro b h
        obtain ⟨hfirst, hprev, _, _, ha, hau, hdlo, hdu, hdep, _, _, _⟩ :=
          hleg b h
        exact ⟨hfirst, hprev, hdep, ha, hau, hdlo, hdu⟩
      · intro t w
        exact ⟨(hterm t w).1, (hterm t w).2.1⟩
      · intro t
        exact ⟨(ht t).2.1 true, (ht t).2.1 false⟩
      · intro t w
        exact (hterm t w).2.2
  exact ⟨fun h => (align (idle_base d x h)).mp h,
    fun h => (align (hg h)).mpr h⟩

-- For every artificial consumption profile, clipping cumulative charging at the upper SOC bound preserves the planned lower bounds by induction.
theorem submitted_iff_base (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ BaseOK d x := by
  constructor
  · rintro ⟨hbat, hins, hcnt, hcell, hev, hsoc, hterm, hpeak, hdem, _⟩
    exact ⟨hbat, hins, hcnt, hcell, hev, hsoc, hterm, hpeak, hdem⟩
  · intro hx
    have hz := idle_base d x hx
    obtain ⟨hbat, hins, hcnt, hcell, hev, hsoc, hterm, hpeak, hdem⟩ := hx
    refine ⟨hbat, hins, hcnt, hcell, hev, hsoc, hterm, hpeak, hdem, ?_⟩
    intro u hu
    have walks (b : B p) :=
      path_spec (limitHi d x b) (u b) (candLoss d b)
        (fun h => ∑ w, gain d x b h w) (x.arrival b) (x.departure b)
        (hu b)
        (fun h => (hsoc b h).1)
        (fun h => (hsoc b h).2.1)
        (fun h => (hsoc b h).2.2.1)
        (fun h => (hsoc b h).2.2.2.2.2.2)
    choose a z hpath using walks
    let y (b : B p) (h : H p b) :=
      portion (gain d x b h) (a b h) (limitHi d x b)
    refine ⟨a, z, y, ?_⟩
    intro b h
    obtain ⟨hfirst, hprev, hdep, ha, hzd, hau, hzu⟩ := hpath b h
    have hgain (w : W p) : 0 ≤ gain d x b h w := by
      unfold gain
      by_cases hw : d.overlap b h w > 0
      · rw [if_pos hw]
        exact mul_nonneg (hcell b h w).2.1 hw.le
      · rw [if_neg hw]
    have hraw (w : W p) :
        gain d x b h w = x.power b h w * d.overlap b h w := by
      rw [gain_eq d x hz, mul_comm]
    have hclip := portion_spec (gain d x b h) (a b h)
      (limitHi d x b) hau hgain
    have hy0 (w : W p) (hw : ¬ d.overlap b h w > 0) : y b h w = 0 := by
      have hle := (hclip.2 w).2.2.1
      have he : gain d x b h w = 0 := if_neg hw
      rw [he] at hle
      exact le_antisymm hle (hclip.2 w).2.1
    have htotal :
        z b h = a b h +
          ∑ w : W p, if d.overlap b h w > 0 then y b h w else 0 := by
      refine hdep.trans (hclip.1.symm.trans ?_)
      apply congrArg (fun s : ℝ => a b h + s)
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : d.overlap b h w > 0
      · rw [if_pos hw]
      · rw [if_neg hw]
        exact hy0 w hw
    have haz : a b h ≤ z b h := by
      rw [hdep]
      exact le_min
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun w _ => hgain w))) hau
    have hbefore (w : W p) :
        (∑ i : W p, if d.overlap b h i > 0 ∧ i.val < w.val then y b h i else 0) =
          partSum (y b h) w.val := by
      unfold partSum
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : d.overlap b h i > 0
      · by_cases hj : i.val < w.val <;> simp [hi, hj]
      · simp [hi, hy0 i hi]
    have hupto (w : W p) :
        (∑ i : W p, if d.overlap b h i > 0 ∧ i.val ≤ w.val then y b h i else 0) =
          ∑ i : W p, if i.val ≤ w.val then y b h i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : d.overlap b h i > 0
      · by_cases hj : i.val ≤ w.val <;> simp [hi, hj]
      · simp [hi, hy0 i hi]
    refine ⟨hfirst, hprev, htotal, ?_⟩
    intro w
    have hwclip := hclip.2 w
    refine ⟨?_, hwclip.2.1, ?_, ?_, ha, hzd,
      (hsoc b h).2.2.2.1.trans ha, haz, hzu⟩
    · by_cases hw : d.overlap b h w > 0
      · simp only [if_pos hw, hbefore w]
        have hr := hwclip.1
        rw [hraw w] at hr
        exact hr
      · rw [if_neg hw]
        exact hy0 w hw
    · exact hwclip.2.2.1.trans (hraw w).le
    · rw [hupto w]
      exact hwclip.2.2.2

def annualReal (δ : ℝ) (n : ℕ) : ℝ :=
  δ / (1 - 1 / (1 + δ) ^ n)

def annualCand (δ : ℝ) (n : ℕ) : ℝ :=
  δ / (1 - Real.rpow (1 + δ) (-(n : ℝ)))

theorem annual_eq (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    annualReal δ n = annualCand δ n := by
  change δ / (1 - 1 / (1 + δ) ^ n) =
    δ / (1 - (1 + δ) ^ (-(n : ℝ)))
  rw [Real.rpow_neg (add_nonneg zero_le_one hδ.le)]
  simp [one_div]

theorem add_parts {a b c d : ℝ} (h₁ : a = c) (h₂ : b = d) :
    a + b = c + d := by
  rw [h₁, h₂]

theorem value_eq (d : Input p) (x : Plan p)
    (hd : (model p).accepts d) :
    (model p).value d x = (submitted p).value d x := by
  have hδ : 0 < d.discount := hd.2.2.1
  have har := annual_eq d.discount hδ
  have hov : ∀ b h w, 0 ≤ d.overlap b h w := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hb⟩ := hd
    exact fun b h w => (((hb b).2 h).2.2.2 w).1
  refine add_parts (add_parts (add_parts (add_parts ?_ ?_) ?_) ?_) ?_
  · apply Finset.sum_congr rfl
    intro r _
    change (∑ e, annualReal d.discount (d.batteryLife e) * d.batteryPrice e *
        realFleet d r * realBit (x.battery r e)) =
      (natFleet d r : ℝ) *
        ∑ e, (natBit (x.battery r e) : ℝ) *
          (annualCand d.discount (d.batteryLife e) * d.batteryPrice e)
    rw [cast_fleet, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [har, cast_bit]
    ring
  · apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro c _
    change (annualReal d.discount d.stationLife * d.stationPrice +
        d.stationMaintenance) * realBit (x.install t c) =
      (natBit (x.install t c) : ℝ) *
        (annualCand d.discount d.stationLife * d.stationPrice +
          d.stationMaintenance)
    rw [har, cast_bit, mul_comm]
  · apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro c _
    change (annualReal d.discount (d.chargerLife c) * d.chargerPrice c +
        d.chargerMaintenance c) * (x.count t c : ℝ) =
      (x.count t c : ℝ) *
        (annualCand d.discount (d.chargerLife c) * d.chargerPrice c +
          d.chargerMaintenance c)
    rw [har, mul_comm]
  · apply congrArg (fun s : ℝ => 365 * s)
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : d.overlap b h w > 0
    · rw [if_pos hw]
      ring
    · have he : d.overlap b h w = 0 := le_antisymm (le_of_not_gt hw) (hov b h w)
      rw [if_neg hw, he, mul_zero, zero_mul]
  · apply congrArg (fun s : ℝ => 12 * s)
    apply Finset.sum_congr rfl
    intro t _
    exact sum_two_bits (fun q => d.demandRate q * x.peakDemand t q)

end BusComparison
end

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    have hm := (BusComparison.base_iff_model d x hd).mpr hx
    exact ⟨x, (BusComparison.submitted_iff_base d x).mpr hm,
      rfl, (BusComparison.value_eq d x hd).symm⟩
  · intro d hd x hx
    have hm := (BusComparison.submitted_iff_base d x).mp hx
    exact ⟨x, (BusComparison.base_iff_model d x hd).mp hm,
      rfl, BusComparison.value_eq d x hd⟩

#print axioms verified
