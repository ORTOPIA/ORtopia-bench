import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

open WholeReference
open scoped BigOperators

noncomputable section

namespace P0348

variable {p : Parameter}

theorem off_of_not_on {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

theorem marked {ι : Type} [Fintype ι] (f : ι → Bool) (i : ι)
    (hi : f i = true) :
    1 ≤ (∑ k, bit (f k)) ∧
    ((∑ k, bit (f k)) ≤ 1 → ∀ j, f j = true → j = i) := by
  classical
  have e : bit (f i) + (∑ k in Finset.univ.erase i, bit (f k)) =
      ∑ k, bit (f k) :=
    Finset.add_sum_erase Finset.univ (fun k => bit (f k)) (Finset.mem_univ i)
  rw [hi, show bit true = 1 from rfl] at e
  refine ⟨by omega, ?_⟩
  intro h j hj
  by_contra hji
  have hm : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have e' : bit (f j) +
      (∑ k in (Finset.univ.erase i).erase j, bit (f k)) =
      ∑ k in Finset.univ.erase i, bit (f k) :=
    Finset.add_sum_erase (Finset.univ.erase i) (fun k => bit (f k)) hm
  rw [hj, show bit true = 1 from rfl] at e'
  omega

theorem find_marked {ι : Type} [Fintype ι] (f : ι → Bool)
    (h : 1 ≤ ∑ k, bit (f k)) : ∃ k, f k = true := by
  by_contra hn
  have hz : (∑ k, bit (f k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    unfold bit
    exact if_neg (fun hq => hn ⟨k, hq⟩)
  omega

theorem minimum_member {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    s.Nonempty → ∃ j ∈ s, ∀ k ∈ s, f j ≤ f k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    obtain ⟨j, hj⟩ := h
    simp at hj
  | @insert a s ha ih =>
    intro h
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hs
      rcases le_total (f a) (f b) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with hka | hks
        · rw [hka]
        · exact hab.trans (hmin k hks)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with hka | hks
        · rw [hka]
          exact hba
        · exact hmin k hks
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hka | hks
      · rw [hka]
      · exact (hs ⟨k, hks⟩).elim

theorem cast_count {ι : Type} (s : Finset ι) (f : ι → Nat) :
    ((∑ i in s, f i : Nat) : ℝ) = ∑ i in s, (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Nat.cast_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

def Flow (x : Plan p) : Prop :=
  (∀ i, arrive x i = 1) ∧
  (∀ r, (∑ i, bit (x.arc (.charge i r))) =
    (∑ i, bit (x.arc (.leave r i)))) ∧
  (∀ r, (∑ i, bit (x.arc (.leave r i))) ≤ 1)

def origin (x : Plan p) : Node p → Prop
  | .inl i => x.arc (.start i) = true
  | .inr _ => False

def link (x : Plan p) : Node p → Node p → Prop
  | .inl i, .inl j => x.arc (.follow i j) = true
  | .inl i, .inr r => x.arc (.charge i r) = true
  | .inr r, .inl j => x.arc (.leave r j) = true
  | .inr _, .inr _ => False

def Rises (x : Plan p) (z : Node p → ℝ) : Prop :=
  ∀ u v, link x u v → z u + 1 ≤ z v

theorem charge_before_leave {x : Plan p} (h : Flow x)
    (r : Copy p) (j : Trip p) (hj : x.arc (.leave r j) = true) :
    ∃ i, x.arc (.charge i r) = true := by
  apply find_marked (fun i => x.arc (.charge i r))
  rw [h.2.1 r]
  exact (marked (fun i => x.arc (.leave r i)) j hj).1

theorem unique_predecessor {x : Plan p} (h : Flow x)
    {u v w : Node p} (eu : link x u w) (ev : link x v w) : u = v := by
  cases w with
  | inl j =>
    have a := h.1 j
    unfold arrive at a
    have followBound : (∑ k, bit (x.arc (.follow k j))) ≤ 1 := by
      omega
    have leaveBound : (∑ r, bit (x.arc (.leave r j))) ≤ 1 := by
      omega
    have clash :
        1 ≤ (∑ k, bit (x.arc (.follow k j))) →
        1 ≤ (∑ r, bit (x.arc (.leave r j))) → False := by
      intro h₁ h₂
      omega
    cases u with
    | inl i =>
      have hi := marked (fun k => x.arc (.follow k j)) i eu
      cases v with
      | inl k =>
        have hk := hi.2 followBound k ev
        exact congrArg (Sum.inl : Trip p → Node p) hk.symm
      | inr r =>
        have hr := (marked (fun k => x.arc (.leave k j)) r ev).1
        exact (clash hi.1 hr).elim
    | inr r =>
      have hr := marked (fun k => x.arc (.leave k j)) r eu
      cases v with
      | inl i =>
        have hi := (marked (fun k => x.arc (.follow k j)) i ev).1
        exact (clash hi hr.1).elim
      | inr s =>
        have hs := hr.2 leaveBound s ev
        exact congrArg (Sum.inr : Copy p → Node p) hs.symm
  | inr r =>
    have a : (∑ i, bit (x.arc (.charge i r))) ≤ 1 :=
      (le_of_eq (h.2.1 r)).trans (h.2.2 r)
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        have hj := (marked (fun k => x.arc (.charge k r)) i eu).2 a j ev
        exact congrArg (Sum.inl : Trip p → Node p) hj.symm
      | inr s => exact False.elim ev
    | inr s => exact False.elim eu

theorem origin_no_predecessor {x : Plan p} (h : Flow x)
    {u v : Node p} (hs : origin x v) (e : link x u v) : False := by
  cases v with
  | inr r => exact hs
  | inl j =>
    change x.arc (.start j) = true at hs
    have a := h.1 j
    unfold arrive at a
    rw [hs, show bit true = 1 from rfl] at a
    cases u with
    | inl i =>
      have hi : 1 ≤ ∑ k, bit (x.arc (.follow k j)) :=
        (marked (fun k => x.arc (.follow k j)) i e).1
      omega
    | inr r =>
      have hr : 1 ≤ ∑ k, bit (x.arc (.leave k j)) :=
        (marked (fun k => x.arc (.leave k j)) r e).1
      omega

inductive Depth {q : Parameter} (x : Plan q) : Node q → Nat → Prop where
  | root {v : Node q} : origin x v → Depth x v 0
  | step {u v : Node q} {n : Nat} :
      Depth x u n → link x u v → Depth x v (n + 1)

theorem depth_unique {x : Plan p} (h : Flow x)
    {v : Node p} {n m : Nat}
    (a : Depth x v n) (b : Depth x v m) : n = m := by
  induction a generalizing m with
  | root hs =>
    cases b with
    | root => rfl
    | step _ e => exact (origin_no_predecessor h hs e).elim
  | step _ e ih =>
    cases b with
    | root hs => exact (origin_no_predecessor h hs e).elim
    | step b' e' =>
      have he := unique_predecessor h e e'
      cases he
      apply congrArg Nat.succ
      apply ih
      exact b'

-- Unique predecessor paths supply private ranks, with zero available for unused nodes even on empty inputs.
theorem ranks_of_reach {x : Plan p} (h : Flow x)
    (hr : ∀ i, reaches x (.inl i)) :
    ∃ z : Node p → ℝ, Rises x z := by
  classical
  have ht : ∀ i : Trip p, ∃ n, Depth x (.inl i) n := by
    intro i
    refine hr i (fun v => ∃ n, Depth x v n) ?_ ?_ ?_ ?_
    · intro j hj
      exact ⟨0, Depth.root (x := x) (v := .inl j) hj⟩
    · intro j k hj e
      obtain ⟨n, hn⟩ := hj
      exact ⟨n + 1, Depth.step (v := .inl k) hn e⟩
    · intro j r hj e
      obtain ⟨n, hn⟩ := hj
      exact ⟨n + 1, Depth.step (v := .inr r) hn e⟩
    · intro r j hr' e
      obtain ⟨n, hn⟩ := hr'
      exact ⟨n + 1, Depth.step (v := .inl j) hn e⟩
  have pick : ∀ v : Node p, ∃ n, (∃ k, Depth x v k) → Depth x v n := by
    intro v
    by_cases hv : ∃ k, Depth x v k
    · obtain ⟨k, hk⟩ := hv
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hk => (hv hk).elim⟩
  let n : Node p → Nat := fun v => Classical.choose (pick v)
  have spec (v : Node p) : (∃ k, Depth x v k) → Depth x v (n v) :=
    Classical.choose_spec (pick v)
  refine ⟨fun v => (n v : ℝ), ?_⟩
  intro u v e
  have hu : ∃ k, Depth x u k := by
    cases u with
    | inl i => exact ht i
    | inr r =>
      cases v with
      | inl j =>
        obtain ⟨i, hi⟩ := charge_before_leave h r j e
        obtain ⟨k, hk⟩ := ht i
        exact ⟨k + 1, Depth.step (v := .inr r) hk hi⟩
      | inr s => exact False.elim e
  have hv : Depth x v (n u + 1) := Depth.step (spec u hu) e
  have hn : n v = n u + 1 :=
    depth_unique h (spec v ⟨n u + 1, hv⟩) hv
  change (n u : ℝ) + 1 ≤ (n v : ℝ)
  apply le_of_eq
  rw [hn, Nat.cast_add, Nat.cast_one]

-- Conversely, a minimum-rank trip outside a closed set contradicts its incoming arc and strict rank increase.
theorem reach_of_ranks {x : Plan p} {z : Node p → ℝ}
    (h : Flow x) (hz : Rises x z) (i : Trip p) :
    reaches x (.inl i) := by
  classical
  intro S hs hf hc hl
  by_contra hn
  let bad := Finset.univ.filter (fun j : Trip p => ¬ S (.inl j))
  have hne : bad.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩⟩
  obtain ⟨j, hj, hmin⟩ :=
    minimum_member bad (fun k => z (.inl k)) hne
  have hj' : ¬ S (.inl j) := (Finset.mem_filter.mp hj).2
  have earlier : ∀ k : Trip p, z (.inl k) < z (.inl j) → S (.inl k) := by
    intro k hk
    by_contra hnk
    have hkb : k ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnk⟩
    exact (not_le_of_gt hk) (hmin k hkb)
  apply hj'
  by_cases hstart : x.arc (.start j) = true
  · exact hs j hstart
  have a := h.1 j
  unfold arrive at a
  have bs : bit (x.arc (.start j)) = 0 := by
    unfold bit
    exact if_neg hstart
  rw [bs] at a
  by_cases hfollow : 1 ≤ ∑ k, bit (x.arc (.follow k j))
  · obtain ⟨k, hk⟩ := find_marked (fun k => x.arc (.follow k j)) hfollow
    have he := hz (.inl k) (.inl j) hk
    exact hf k j (earlier k (by linarith only [he])) hk
  · have hleave : 1 ≤ ∑ r, bit (x.arc (.leave r j)) := by omega
    obtain ⟨r, hr⟩ := find_marked (fun r => x.arc (.leave r j)) hleave
    obtain ⟨k, hk⟩ := charge_before_leave h r j hr
    have he₁ := hz (.inl k) (.inr r) hk
    have he₂ := hz (.inr r) (.inl j) hr
    have hsk := earlier k (by linarith only [he₁, he₂])
    exact hl r j (hc k r hsk hk) hr

def Permitted (d : Input p) (x : Plan p) : Prop :=
  ∀ a, x.arc a = true → d.allowed a = true

section
open Classical
attribute [local instance] Classical.propDecidable

def masked (d : Input p) (x : Plan p) (a : Arc p) : Nat :=
  if d.allowed a = true ∧ x.arc a = true then 1 else 0

end

theorem masked_eq {d : Input p} {x : Plan p} (ha : Permitted d x) :
    masked d x = fun a => bit (x.arc a) := by
  funext a
  unfold masked bit
  by_cases h : x.arc a = true
  · have ht : d.allowed a = true ∧ x.arc a = true := ⟨ha a h, h⟩
    rw [if_pos ht, if_pos h]
  · have hn : ¬ (d.allowed a = true ∧ x.arc a = true) :=
      fun q => h q.2
    rw [if_neg hn, if_neg h]

theorem selected_eq {d : Input p} {x : Plan p} (ha : Permitted d x) :
    (fun a : Arc p => d.allowed a = true ∧ x.arc a = true) =
    (fun a : Arc p => x.arc a = true) := by
  funext a
  exact propext ⟨fun h => h.2, fun h => ⟨ha a h, h⟩⟩

def rules (d : Input p) (x : Plan p) (z : Node p → ℝ)
    (c : Arc p → Nat) (t : Arc p → Prop) : Prop :=
  (∀ a, ¬ d.allowed a = true → x.arc a = false) ∧
  (∀ i r, ¬ d.allowed (.charge i r) = true →
    x.chargeStart i r = 0 ∧ x.chargeEnd i r = 0) ∧
  (∀ i, (∑ j, c (.follow i j)) + (∑ r, c (.charge i r)) +
    c (.finish i) = 1) ∧
  (∀ i, (∑ j, c (.follow j i)) + (∑ r, c (.leave r i)) +
    c (.start i) =
    (∑ j, c (.follow i j)) + (∑ r, c (.charge i r)) +
    c (.finish i)) ∧
  (∀ r, (∑ i, c (.leave r i)) ≤ 1) ∧
  (∀ r, (∑ i, c (.charge i r)) = (∑ i, c (.leave r i))) ∧
  ((∑ i, c (.start i)) = (∑ i, c (.finish i)) ∧
    (∑ i, c (.finish i)) ≤ d.maxVehicles) ∧
  (∀ i j, t (.follow i j) → z (.inl j) ≥ z (.inl i) + 1) ∧
  (∀ i r, t (.charge i r) → z (.inr r) ≥ z (.inl i) + 1) ∧
  (∀ r j, t (.leave r j) → z (.inl j) ≥ z (.inr r) + 1) ∧
  (∀ v, 0 ≤ x.state v ∧ x.state v ≤ d.battery) ∧
  (∀ i, x.state (.inl i) ≥ d.consumption i + d.reserve i) ∧
  (∀ i j, t (.follow i j) →
    x.state (.inl j) ≤ x.state (.inl i) - d.consumption i -
      d.travelEnergy (.follow i j)) ∧
  (∀ j, t (.start j) →
    x.state (.inl j) ≤ d.battery - d.travelEnergy (.start j)) ∧
  (∀ i r, t (.charge i r) →
    x.state (.inr r) ≤ x.state (.inl i) - d.consumption i -
      d.travelEnergy (.charge i r)) ∧
  (∀ r j, t (.leave r j) →
    x.state (.inl j) ≤ d.battery - d.travelEnergy (.leave r j)) ∧
  (∀ i, t (.finish i) →
    x.state (.inl i) - d.consumption i - d.travelEnergy (.finish i) ≥ 0) ∧
  (∀ i j, t (.follow i j) →
    d.endTrip i + d.travelTime (.follow i j) ≤ d.beginTrip j) ∧
  (∀ i r, d.allowed (.charge i r) = true →
    0 ≤ x.chargeStart i r ∧ x.chargeStart i r ≤ x.chargeEnd i r) ∧
  (∀ i r, d.allowed (.charge i r) = true ∧ x.arc (.charge i r) = false →
    x.chargeStart i r = 0 ∧ x.chargeEnd i r = 0) ∧
  (∀ i r, t (.charge i r) →
    x.chargeStart i r = d.endTrip i + d.travelTime (.charge i r)) ∧
  (∀ i r, t (.charge i r) →
    x.chargeEnd i r - x.chargeStart i r =
      (d.battery - x.state (.inr r)) / d.chargeRate) ∧
  (∀ i r j, t (.charge i r) ∧ t (.leave r j) →
    x.chargeEnd i r + d.travelTime (.leave r j) ≤ d.beginTrip j)

theorem normalized (d : Input p) (x : Plan p) (z : Node p → ℝ)
    (ha : Permitted d x) :
    (submitted p).feasible d (x, z) ↔
      rules d x z (fun a => bit (x.arc a)) (fun a => x.arc a = true) := by
  change rules d x z (masked d x)
    (fun a => d.allowed a = true ∧ x.arc a = true) ↔ _
  rw [masked_eq ha, selected_eq ha]

theorem candidate_permitted (d : Input p) (x : Plan p) (z : Node p → ℝ)
    (h : (submitted p).feasible d (x, z)) : Permitted d x := by
  have hoff : ∀ a, ¬ d.allowed a = true → x.arc a = false := h.1
  intro a hx
  by_contra hn
  exact (show false ≠ true by decide) ((hoff a hn).symm.trans hx)

theorem lift_reference (d : Input p) (x : Plan p) (hx : feasible d x) :
    ∃ z : Node p → ℝ, (submitted p).feasible d (x, z) := by
  rcases hx with ⟨ha, ht, hc, he, hm, hb, hr, hf, hq, hl, hs, hv, hend⟩
  have flow : Flow x :=
    ⟨fun i => (ht i).2.1.trans (ht i).1,
      fun r => (hc r).2.symm, fun r => (hc r).1⟩
  obtain ⟨z, hz⟩ := ranks_of_reach flow (fun i => (ht i).2.2)
  have hoff : ∀ a, ¬ d.allowed a = true → x.arc a = false := by
    intro a hn
    exact off_of_not_on (fun h => hn (ha a h))
  have inactive : ∀ i r, x.arc (.charge i r) = false →
      x.chargeStart i r = 0 ∧ x.chargeEnd i r = 0 := by
    intro i r h
    have v := (hq i r).2.2
    have hn : x.arc (.charge i r) ≠ true := by
      rw [h]
      decide
    rw [if_neg hn] at v
    exact v
  have active : ∀ i r, x.arc (.charge i r) = true →
      x.chargeStart i r = d.endTrip i + d.travelTime (.charge i r) ∧
      x.chargeEnd i r = x.chargeStart i r +
        (d.battery - x.state (.inr r)) / d.chargeRate ∧
      x.state (.inr r) ≤ x.state (.inl i) - d.consumption i -
        d.travelEnergy (.charge i r) := by
    intro i r h
    have v := (hq i r).2.2
    rw [if_pos h] at v
    exact v
  refine ⟨z, (normalized d x z ha).mpr ?_⟩
  refine ⟨hoff,
    fun i r hn => inactive i r (hoff (.charge i r) hn),
    fun i => (ht i).1,
    fun i => (ht i).2.1,
    fun r => (hc r).1,
    fun r => (hc r).2.symm,
    ⟨he, (le_of_eq he.symm).trans hm⟩,
    fun i j h => hz (.inl i) (.inl j) h,
    fun i r h => hz (.inl i) (.inr r) h,
    fun r j h => hz (.inr r) (.inl j) h,
    hb, hr,
    fun i j h => (hf i j h).2,
    hs,
    fun i r h => (active i r h).2.2,
    hv, hend,
    fun i j h => (hf i j h).1,
    fun i r _ => ⟨(hq i r).1, (hq i r).2.1⟩,
    fun i r h => inactive i r h.2,
    fun i r h => (active i r h).1,
    ?_,
    fun i r j h => hl i r j h.1 h.2⟩
  intro i r h
  exact sub_eq_iff_eq_add.mpr
    ((active i r h).2.1.trans (add_comm _ _))

theorem project_candidate (d : Input p) (x : Plan p) (z : Node p → ℝ)
    (hx : (submitted p).feasible d (x, z)) : feasible d x := by
  have ha := candidate_permitted d x z hx
  rcases (normalized d x z ha).mp hx with
    ⟨hoff, hzero, hdep, harr, hbound, hbal, ⟨he, hm⟩,
      hrf, hrc, hrl, hb, hr, hfe, hs, hce, hv, hend, hft,
      hord, hinactive, hstart, hdur, hl⟩
  have flow : Flow x :=
    ⟨fun i => (harr i).trans (hdep i), hbal, hbound⟩
  have hz : Rises x z := by
    intro u v h
    cases u with
    | inl i =>
      cases v with
      | inl j => exact hrf i j h
      | inr r => exact hrc i r h
    | inr r =>
      cases v with
      | inl j => exact hrl r j h
      | inr s => exact False.elim h
  refine ⟨ha,
    fun i => ⟨hdep i, harr i, reach_of_ranks flow hz i⟩,
    fun r => ⟨hbound r, (hbal r).symm⟩,
    he, (le_of_eq he).trans hm,
    hb, hr,
    fun i j h => ⟨hft i j h, hfe i j h⟩,
    ?_,
    fun i r j h₁ h₂ => hl i r j ⟨h₁, h₂⟩,
    hs, hv, hend⟩
  intro i r
  have ho : 0 ≤ x.chargeStart i r ∧
      x.chargeStart i r ≤ x.chargeEnd i r := by
    by_cases h : d.allowed (.charge i r) = true
    · exact hord i r h
    · obtain ⟨h₁, h₂⟩ := hzero i r h
      rw [h₁, h₂]
      exact ⟨le_rfl, le_rfl⟩
  refine ⟨ho.1, ho.2, ?_⟩
  by_cases h : x.arc (.charge i r) = true
  · rw [if_pos h]
    refine ⟨hstart i r h, ?_, hce i r h⟩
    exact (sub_eq_iff_eq_add.mp (hdur i r h)).trans (add_comm _ _)
  · rw [if_neg h]
    by_cases hallowed : d.allowed (.charge i r) = true
    · exact hinactive i r ⟨hallowed, off_of_not_on h⟩
    · exact hzero i r hallowed

def price (d : Input p) (x : Plan p) (c : Arc p → Nat) : ℝ :=
  d.fixed * ((∑ i, c (.start i) : Nat) : ℝ) +
    ∑ i, ∑ r, (c (.charge i r) : ℝ) *
      chargeCost d (x.chargeStart i r) (x.chargeEnd i r)

theorem same_value (d : Input p) (x : Plan p) (z : Node p → ℝ)
    (ha : Permitted d x) :
    (submitted p).value d (x, z) = (model p).value d x := by
  change price d x (masked d x) =
    d.fixed * (∑ i, (bit (x.arc (.start i)) : ℝ)) +
    ∑ i, ∑ r, if x.arc (.charge i r) then
      chargeCost d (x.chargeStart i r) (x.chargeEnd i r) else 0
  rw [masked_eq ha]
  unfold price
  rw [cast_count Finset.univ (fun i : Trip p => bit (x.arc (.start i)))]
  apply congrArg
    (fun t : ℝ => d.fixed * (∑ i, (bit (x.arc (.start i)) : ℝ)) + t)
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : x.arc (.charge i r) = true
  · simp only [bit, if_pos h, Nat.cast_one, one_mul]
  · simp only [bit, if_neg h, Nat.cast_zero, zero_mul]

end P0348

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    change WholeReference.Plan p at x
    change WholeReference.feasible d x at hx
    obtain ⟨z, hz⟩ := P0348.lift_reference d x hx
    exact ⟨(x, z), hz, rfl, P0348.same_value d x z hx.1⟩
  · intro d hd y hy
    change WholeReference.Plan p × (WholeReference.Node p → ℝ) at y
    rcases y with ⟨x, z⟩
    have hx := P0348.project_candidate d x z hy
    exact ⟨x, hx, rfl, (P0348.same_value d x z hx.1).symm⟩

end

#print axioms verified
