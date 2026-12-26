"""Pointwise transfer of rider counts and driver conservation.

All time-change facts are explicit premises.  Plan and value agreement
does not require uniqueness of an unobserved state or any distributional
identification of policies.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Real.Basic")

HELPERS = r"""
namespace StochasticFlow
open WholeReference
open scoped BigOperators

abbrev Queue (p : Parameter) := I p → p.Sample → ℝ → ℕ
abbrev Matches (p : Parameter) := I p → J p → p.Sample → ℝ → ℕ
abbrev Raw (p : Parameter) := Plan p × Queue p × Queue p × Matches p

theorem balance (q gone initial arrived : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    (q:ℝ) + (gone:ℝ) + (∑ j, (m j:ℝ)) = (initial:ℝ) + (arrived:ℝ) ↔
      q + gone + (∑ j, m j) = initial + arrived := by
  simp only [← Nat.cast_sum, ← Nat.cast_add, Nat.cast_inj]

theorem matchCount {n : ℕ} (count : ℕ) (success : Fin n → Prop) (test : ℕ → Prop)
    [DecidablePred success] [DecidablePred test] (same : ∀ k, success k ↔ test k.val) :
    (count:ℝ) = (∑ k, if success k then (1:ℝ) else 0) ↔
      count = ∑ k ∈ Finset.range n, if test k then (1:ℕ) else 0 := by
  have cells (k : Fin n) : (if success k then (1:ℝ) else 0) =
      (↑(if test k.val then (1:ℕ) else 0) : ℝ) := by
    by_cases hs : success k
    · simp [hs, (same k).mp hs]
    · simp [hs, mt (same k).mpr hs]
  rw [Finset.sum_range]
  simp only [cells, ← Nat.cast_sum, Nat.cast_inj]

variable {p : Parameter}

def realFlow (d : Input p) (y : Raw p) (arrived : Queue p) : Prop :=
  ∀ i ω t, t ≥ 0 ∧ t ≤ d.horizon →
    (y.2.1 i ω t : ℝ) + (y.2.2.1 i ω t : ℝ) + (∑ j, (y.2.2.2 i j ω t : ℝ)) =
      (d.initial ω i : ℝ) + (arrived i ω t : ℝ)

def natFlow (d : Input p) (x : Run p) (arrived gone : Queue p) : Prop :=
  ∀ i ω t, 0 ≤ t → t ≤ d.horizon →
    x.pool i ω t + gone i ω t + (∑ j, x.matched i j ω t) = d.initial ω i + arrived i ω t

theorem balanceAt (d : Input p) (x : Run p) (y : Raw p) (i : I p) (ω : p.Sample) (t : ℝ)
    (entry arrived gone : ℕ)
    (hq : y.2.1 i ω t = x.pool i ω t) (he : y.2.2.1 i ω t = gone)
    (hm : ∀ j, y.2.2.2 i j ω t = x.matched i j ω t) (ha : entry = arrived) :
    (y.2.1 i ω t : ℝ) + (y.2.2.1 i ω t : ℝ) + (∑ j, (y.2.2.2 i j ω t : ℝ)) =
      (d.initial ω i : ℝ) + (entry:ℝ) ↔
    x.pool i ω t + gone + (∑ j, x.matched i j ω t) = d.initial ω i + arrived := by
  simp only [hq, he, hm, ha]
  exact balance _ _ _ _ (fun j => x.matched i j ω t)

theorem balanceAll (d : Input p) (x : Run p) (y : Raw p) (entry arrived gone : Queue p)
    (hq : ∀ i ω t, 0 ≤ t → t ≤ d.horizon → y.2.1 i ω t = x.pool i ω t)
    (he : ∀ i ω t, 0 ≤ t → t ≤ d.horizon → y.2.2.1 i ω t = gone i ω t)
    (hm : ∀ i j ω t, 0 ≤ t → t ≤ d.horizon → y.2.2.2 i j ω t = x.matched i j ω t)
    (ha : ∀ i ω t, 0 ≤ t → t ≤ d.horizon → entry i ω t = arrived i ω t) :
    realFlow d y entry ↔ natFlow d x arrived gone := by
  have bridge := fun i ω t l r =>
    balanceAt d x y i ω t _ _ _ (hq i ω t l r) (he i ω t l r)
      (fun j => hm i j ω t l r) (ha i ω t l r)
  exact ⟨fun f i ω t l r => (bridge i ω t l r).mp (f i ω t ⟨l,r⟩),
         fun f i ω t h => (bridge i ω t h.1 h.2).mpr (f i ω t h.1 h.2)⟩

theorem poolBound (d : Input p) (x : Run p) (arrived gone : Queue p)
    (flow : natFlow d x arrived gone) (i : I p) (ω : p.Sample) (t : ℝ)
    (l : 0 ≤ t) (r : t ≤ d.horizon) :
    x.pool i ω t ≤ d.initial ω i + arrived i ω t := by
  rw [← flow i ω t l r]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

def terminal (d : Input p) (y : Raw p) : Value p :=
  fun ω => ∑ i, ∑ j, d.weight i j * (y.2.2.2 i j ω d.horizon : ℝ)

theorem pointValue (d : Input p) (x : Run p) (y : Raw p)
    (hm : ∀ i j ω, x.matched i j ω d.horizon = y.2.2.2 i j ω d.horizon) :
    (gold p).value d x = terminal d y := by
  funext ω
  change (∑ i, ∑ j, d.weight i j * (x.matched i j ω d.horizon : ℝ)) = _
  simp only [terminal, hm]

theorem observable (d : Input p) (x : Run p) (y : Raw p)
    (hpol : x.policy = y.1)
    (hm : ∀ i j ω, x.matched i j ω d.horizon = y.2.2.2 i j ω d.horizon) :
    (gold p).observe d x = y.1 ∧ (gold p).value d x = terminal d y :=
  ⟨hpol, pointValue d x y hm⟩
end StochasticFlow
"""
