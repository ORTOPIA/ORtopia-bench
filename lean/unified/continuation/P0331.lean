import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section
open Classical
open WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace RouteCheck

private def tick (b : Bool) : ℕ := if b = true then 1 else 0

private def weight (b : Bool) : ℝ := if b = true then 1 else 0

private theorem binary (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem weight_eq (b : Bool) : weight b = bit b := by
  cases b <;> simp [weight, bit]

private theorem bit_false : bit false = 0 := by
  simp [bit]

private theorem cast_tick (b : Bool) : (tick b : ℝ) = bit b := by
  cases b <;> simp [tick, bit]

private theorem cast_mask (P : Prop) [Decidable P] (b : Bool) :
    ((if P then tick b else 0 : ℕ) : ℝ) =
      bit (if P then b else false) := by
  by_cases h : P
  · simp only [if_pos h, cast_tick]
  · simp only [if_neg h, Nat.cast_zero, bit_false]

private theorem nat_eq_real (m n : ℕ) :
    m = n ↔ (m : ℝ) = (n : ℝ) :=
  Iff.symm Nat.cast_inj

private theorem nat_le_real (m n : ℕ) :
    m ≤ n ↔ (m : ℝ) ≤ (n : ℝ) :=
  Iff.symm Nat.cast_le

private theorem cast_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    ((∑ i in s, f i : ℕ) : ℝ) = ∑ i in s, (f i : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Nat.cast_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Nat.cast_add, ih]

private theorem willing_iff (a b : Bool) :
    ((a = false ∨ a = true) ∧ tick a ≤ tick b) ↔
      (a = true → b = true) := by
  cases a <;> cases b <;> simp [tick]

private theorem reorder (a b c : ℝ) :
    a + (b + c) = a + c + b := by
  rw [add_comm b c, add_assoc]

-- Removing diagonal arcs preserves every off-diagonal constraint and cost.
private def clean {n : ℕ} (f : Fleet n) : Fleet n :=
  ⟨fun i j => if i ≠ j then f.used i j else false,
   fun i j => if i ≠ j then f.load i j else 0,
   f.visit⟩

private def displayed {p : Parameter} (x : Plan p) : Plan p :=
  ⟨clean x.professional, clean x.supply,
   fun l => clean (x.localFleet l), x.occasional⟩

private theorem clean_diag {n : ℕ} (f : Fleet n) (i : Node n) :
    (clean f).used i i = false ∧ (clean f).load i i = 0 := by
  have h : ¬ (i ≠ i) := fun e => e rfl
  constructor
  · simp only [clean, if_neg h]
  · simp only [clean, if_neg h]

private theorem used_off {n : ℕ} (f : Fleet n) {i j : Node n}
    (h : i ≠ j) : (clean f).used i j = f.used i j := by
  simp only [clean, if_pos h]

private theorem load_off {n : ℕ} (f : Fleet n) {i j : Node n}
    (h : i ≠ j) : (clean f).load i j = f.load i j := by
  simp only [clean, if_pos h]

private theorem to_depot {n : ℕ} (i : Fin n) :
    some i ≠ (none : Node n) := by
  intro h
  cases h

private theorem from_depot {n : ℕ} (i : Fin n) :
    (none : Node n) ≠ some i := by
  intro h
  cases h

private theorem clean_fixed {n : ℕ} {f : Fleet n} {C : ℝ}
    {q : Fin n → ℝ} (hf : fleetOk f C q) : clean f = f := by
  have hu : (clean f).used = f.used := by
    funext i j
    by_cases h : i = j
    · subst j
      exact (clean_diag f i).1.trans (hf.1 i).1.symm
    · exact used_off f h
  have hl : (clean f).load = f.load := by
    funext i j
    by_cases h : i = j
    · subst j
      exact (clean_diag f i).2.trans (hf.1 i).2.symm
    · exact load_off f h
  change Fleet.mk (clean f).used (clean f).load f.visit =
    Fleet.mk f.used f.load f.visit
  rw [hu, hl]

private theorem displayed_fixed {p : Parameter} {d : Input p}
    {x : Plan p} (hx : feasible d x) : displayed x = x := by
  rcases hx with ⟨_, _, _, _, hp, hs, hl⟩
  have he : (fun l => clean (x.localFleet l)) = x.localFleet :=
    funext fun l => clean_fixed (hl l)
  unfold displayed
  rw [clean_fixed hp, clean_fixed hs, he]

private def routes {n : ℕ} (f : Fleet n) (C : ℝ)
    (q : Fin n → ℝ) : Prop :=
  (∀ i j : Node n, i ≠ j →
    f.used i j = false ∨ f.used i j = true) ∧
  (∀ i j : Node n, i ≠ j → f.load i j ≥ 0) ∧
  (∀ i j : Node n, i ≠ j →
    f.load i j ≤ C * weight (f.used i j)) ∧
  (∀ i j : Node n, i ≠ j → j = none → f.load i j = 0) ∧
  (∀ i : Fin n,
    (∑ j : Node n, if some i ≠ j then tick (f.used (some i) j) else 0) =
      tick (f.visit i)) ∧
  (∀ i : Fin n,
    (∑ j : Node n, if j ≠ some i then tick (f.used j (some i)) else 0) =
      tick (f.visit i)) ∧
  (∑ i : Fin n, tick (f.used none (some i))) =
    (∑ i : Fin n, tick (f.used (some i) none)) ∧
  (∀ i : Fin n,
    (∑ j : Node n, (clean f).load j (some i)) -
      (∑ j : Node n, (clean f).load (some i) j) = q i) ∧
  (∑ i : Fin n, f.load (some i) none) -
    (∑ i : Fin n, f.load none (some i)) =
      (0 : ℝ) - ∑ i, q i

private theorem routes_iff {n : ℕ} (f : Fleet n) (C : ℝ)
    (q : Fin n → ℝ) :
    routes f C q ↔ fleetOk (clean f) C q := by
  have hu₁ (i : Fin n) :
      (clean f).used none (some i) = f.used none (some i) :=
    used_off f (from_depot i)
  have hu₂ (i : Fin n) :
      (clean f).used (some i) none = f.used (some i) none :=
    used_off f (to_depot i)
  have hl₁ (i : Fin n) :
      (clean f).load none (some i) = f.load none (some i) :=
    load_off f (from_depot i)
  have hl₂ (i : Fin n) :
      (clean f).load (some i) none = f.load (some i) none :=
    load_off f (to_depot i)
  simp only [routes, fleetOk, nat_eq_real, cast_sum, cast_mask,
    cast_tick, weight_eq, Finset.sum_sub_distrib, zero_sub,
    hu₁, hu₂, hl₁, hl₂]
  constructor
  · rintro ⟨_, hn, hc, hr, ho, hi, hd, hf, hb⟩
    refine ⟨clean_diag f, fun i => ⟨ho i, hi i⟩, hd, hf, hb, ?_,
      fun i => hr (some i) none (to_depot i) rfl⟩
    intro i j hij
    rw [load_off f hij, used_off f hij]
    exact ⟨hn i j hij, hc i j hij⟩
  · rintro ⟨_, hv, hd, hf, hb, hc, hr⟩
    refine ⟨fun i j _ => binary (f.used i j), ?_, ?_, ?_,
      fun i => (hv i).1, fun i => (hv i).2, hd, hf, hb⟩
    · intro i j hij
      have h := (hc i j hij).1
      rw [load_off f hij] at h
      exact h
    · intro i j hij
      have h := (hc i j hij).2
      rw [load_off f hij, used_off f hij] at h
      exact h
    · intro i j hij hj
      subst j
      cases i with
      | none => exact False.elim (hij rfl)
      | some i => exact hr i

private def volume {p : Parameter} (d : Input p) (x : Plan p)
    (l : Fin p.lockers) : ℝ :=
  (∑ k, d.collectDemand k *
    (if d.pickup k = some l then (1 : ℝ) else 0)) +
  ((∑ c, ∑ k, d.homeDemand c *
    (weight (x.occasional c k) *
      (if d.pickup k = some l then (1 : ℝ) else 0))) +
   (∑ c, d.homeDemand c * weight ((x.localFleet l).visit c)))

-- Interchanging the two finite sums groups occasional deliveries by pickup.
private theorem volume_eq {p : Parameter} (d : Input p) (x : Plan p)
    (l : Fin p.lockers) : volume d x l = loadDemand d x l := by
  simp only [volume, loadDemand, weight_eq]
  rw [← add_assoc]
  refine congrArg
    (fun z : ℝ => z + ∑ c, d.homeDemand c * bit ((x.localFleet l).visit c)) ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases h : d.pickup k = some l
  · simp [h]
  · simp [h]

private def assignment {p : Parameter} (d : Input p) (x : Plan p)
    (w : Fin p.lockers → ℝ) : Prop :=
  (∀ c k,
    (x.occasional c k = false ∨ x.occasional c k = true) ∧
      tick (x.occasional c k) ≤ tick (d.willing c k)) ∧
  (∀ l, w l = volume d x l) ∧
  (∀ l, w l ≤ d.storage l * weight (x.supply.visit l)) ∧
  (∀ c, tick (x.professional.visit c) +
    ((∑ l, tick ((x.localFleet l).visit c)) +
      (∑ k, tick (x.occasional c k))) = 1) ∧
  (∀ k, (∑ c, tick (x.occasional c k)) ≤ 1)

private theorem grouped {p : Parameter} (d : Input p) (x : Plan p)
    (w : Fin p.lockers → ℝ) :
    (submitted p).feasible d (x, w) ↔
      assignment d x w ∧
      routes x.professional d.professionalCapacity
        (fun c => d.homeDemand c * weight (x.professional.visit c)) ∧
      routes x.supply d.supplyCapacity w ∧
      (∀ l, routes (x.localFleet l) (d.localCapacity l)
        (fun c => d.homeDemand c * weight ((x.localFleet l).visit c))) := by
  constructor
  · rintro ⟨_, _, _, hw, he, hb, hs, hk,
      a₁, b₁, c₁, e₁, f₁, g₁, h₁, i₁, j₁,
      a₂, b₂, c₂, e₂, f₂, g₂, h₂, i₂, j₂,
      a₃, b₃, c₃, e₃, f₃, g₃, h₃, i₃, j₃⟩
    exact ⟨⟨hw, he, hb, hs, hk⟩,
      ⟨a₁, b₁, c₁, e₁, f₁, g₁, h₁, i₁, j₁⟩,
      ⟨a₂, b₂, c₂, e₂, f₂, g₂, h₂, i₂, j₂⟩,
      fun l => ⟨a₃ l, b₃ l, c₃ l, e₃ l, f₃ l, g₃ l,
        h₃ l, i₃ l, j₃ l⟩⟩
  · rintro ⟨⟨hw, he, hb, hs, hk⟩,
      ⟨a₁, b₁, c₁, e₁, f₁, g₁, h₁, i₁, j₁⟩,
      ⟨a₂, b₂, c₂, e₂, f₂, g₂, h₂, i₂, j₂⟩, hl⟩
    exact ⟨fun c => binary (x.professional.visit c),
      fun l c => binary ((x.localFleet l).visit c),
      fun l => binary (x.supply.visit l),
      hw, he, hb, hs, hk,
      a₁, b₁, c₁, e₁, f₁, g₁, h₁, i₁, j₁,
      a₂, b₂, c₂, e₂, f₂, g₂, h₂, i₂, j₂,
      fun l => (hl l).1,
      fun l => (hl l).2.1,
      fun l => (hl l).2.2.1,
      fun l => (hl l).2.2.2.1,
      fun l => (hl l).2.2.2.2.1,
      fun l => (hl l).2.2.2.2.2.1,
      fun l => (hl l).2.2.2.2.2.2.1,
      fun l => (hl l).2.2.2.2.2.2.2.1,
      fun l => (hl l).2.2.2.2.2.2.2.2⟩

private theorem bridge {p : Parameter} (d : Input p) (x : Plan p)
    (w : Fin p.lockers → ℝ) :
    (submitted p).feasible d (x, w) ↔
      w = loadDemand d x ∧ feasible d (displayed x) := by
  rw [grouped]
  simp only [assignment, willing_iff, volume_eq, routes_iff, weight_eq]
  simp only [nat_eq_real, nat_le_real, Nat.cast_add, Nat.cast_one,
    cast_sum, cast_tick, reorder]
  constructor
  · rintro ⟨⟨hw, he, hb, hs, hk⟩, hp, hu, hl⟩
    have ew : w = loadDemand d x := funext he
    subst w
    exact ⟨rfl, hw, hs, hk, hb, hp, hu, hl⟩
  · rintro ⟨ew, hf⟩
    subst w
    rcases hf with ⟨hw, hs, hk, hb, hp, hu, hl⟩
    exact ⟨⟨hw, fun _ => rfl, hb, hs, hk⟩, hp, hu, hl⟩

private def fare {n : ℕ} (f : Fleet n) (c : Arcs n ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then c i j * weight (f.used i j) else 0

private theorem fare_eq {n : ℕ} (f : Fleet n) (c : Arcs n ℝ) :
    fare f c = fleetCost (clean f) c := by
  unfold fare fleetCost
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i ≠ j
  · simp only [clean, if_pos h, weight_eq]
  · simp only [clean, if_neg h, bit_false, mul_zero]

private theorem score_eq {p : Parameter} (d : Input p) (x : Plan p)
    (w : Fin p.lockers → ℝ) :
    (submitted p).value d (x, w) = (model p).value d (displayed x) := by
  change
    (fare x.supply d.supplyCost + fare x.professional d.professionalCost) +
      ((∑ l, fare (x.localFleet l) (d.localCost l)) +
       (∑ c, ∑ k, d.compensation c k * weight (x.occasional c k))) =
      (model p).value d (displayed x)
  simp only [fare_eq, weight_eq, model, displayed, add_assoc]

theorem forward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (model p) (submitted p) := by
  intro d _ x hx
  have he : displayed x = x := displayed_fixed (d := d) (x := x) hx
  refine ⟨(x, loadDemand d x), ?_, he, ?_⟩
  · refine (bridge d x (loadDemand d x)).mpr ⟨rfl, ?_⟩
    rw [he]
    exact hx
  · exact (score_eq d x (loadDemand d x)).trans
      (congrArg ((model p).value d) he)

theorem backward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (submitted p) (model p) := by
  intro d _ y hy
  change Plan p × (Fin p.lockers → ℝ) at y
  rcases y with ⟨x, w⟩
  exact ⟨displayed x, ((bridge d x w).mp hy).2, rfl, (score_eq d x w).symm⟩

end RouteCheck

end

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  exact PlanGraph.equivalentOfTransfers rfl
    (RouteCheck.forward p) (RouteCheck.backward p)

#print axioms verified
