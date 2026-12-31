import PlanGraph
import Submission

set_option autoImplicit false
set_option maxHeartbeats 1700000
open WholeReference PlanGraph
open scoped BigOperators
namespace Schedule75
noncomputable section

-- An allowed selection is recorded once in the public plan. The reference
-- counts Booleans as naturals; the submission uses real-valued indicators.
private def count (b : Bool) : ℕ := if b then 1 else 0

private theorem castBit (b : Bool) :
    (if b then (1 : ℝ) else 0) = (count b : ℝ) := by
  cases b <;> simp [count]

private theorem atMostOne (b : Bool) : (count b : ℝ) ≤ 1 := by
  cases b <;> simp [count]

private theorem totals {n : ℕ} (f : Fin n → ℕ) (b : ℕ) :
    (∑ i, (f i : ℝ)) = (b : ℝ) ↔ (∑ i, f i) = b := by
  rw [← Nat.cast_sum, Nat.cast_inj]

private theorem one {n : ℕ} (f : Fin n → ℕ) :
    (∑ i, (f i : ℝ)) = 1 ↔ (∑ i, f i) = 1 := by
  simpa only [Nat.cast_one] using totals f 1

private def pack {p : Parameter} (d : Input p) (x : Raw p) : (submitted p).Raw d :=
  (x.toPlan, x.used, x.order, x.makespan)

-- This equivalence of feasible schedules does not need any extra horizon
-- condition or a restriction to optimum schedules.
private theorem rows {p : Parameter} (d : Input p) (x : Raw p) :
    (model p).feasible d x ↔ (submitted p).feasible d (pack d x) := by
  have reduce (ha : ∀ i g r, x.choice i g r = true → d.allows i g r = true) :
      (model p).feasible d x ↔ (submitted p).feasible d (pack d x) := by
    have mask (i g r) :
        (if d.allows i g r = true ∧ x.choice i g r = true then (1 : ℝ) else 0) =
        (count (x.choice i g r) : ℝ) := by
      cases h : x.choice i g r
      · simp [count]
      · simp [ha i g r h, count]
    have charge (i g r) :
        (if d.allows i g r then d.duration i r * (count (x.choice i g r) : ℝ) else 0) =
          d.duration i r * (count (x.choice i g r) : ℝ) := by
      cases h : x.choice i g r
      · simp [count]
      · simp [ha i g r h]
    simp only [submitted, pack, mask, castBit, charge]
    constructor
    · rintro ⟨⟨_,hc,hu,hd,ht,hm,hp⟩,hr⟩
      have usage (i r) :
          (∑ g, (count (x.choice i g r) : ℝ)) = (count (x.used i r) : ℝ) :=
        (totals (fun g => count (x.choice i g r)) _).mpr (hu i r)
      exact ⟨ha,fun i g => (one (fun r => count (x.choice i g r))).mpr (hc i g),
        fun i r => le_trans (le_of_eq (usage i r)) (atMostOne _),
        fun i r => (usage i r).symm, fun i => (ht i).2.1, hd,
        fun i => (ht i).1, fun i => add_nonneg (ht i).1 (ht i).2.1, hp,
        fun i j r h => (hr i j r h).1, fun i j r h => (hr i j r h).2,
        fun i => (ht i).2.2, hm⟩
    · rintro ⟨_,hc,_,hu,hl,hd,hs,_,hp,hf,hb,ht,hm⟩
      exact ⟨⟨ha,fun i g => (one (fun r => count (x.choice i g r))).mp (hc i g),
        fun i r => (totals (fun g => count (x.choice i g r)) (count (x.used i r))).mp
          (hu i r).symm,hd,fun i => ⟨hs i, hl i, ht i⟩,hm,hp⟩,
        fun i j r h => ⟨hf i j r h, hb i j r h⟩⟩
  exact ⟨fun h => (reduce h.1.1).mp h, fun h => (reduce h.1).mpr h⟩

theorem strictP0075 (p : GParam) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d _ x hx
    exact ⟨pack d x, (rows d x).mp hx, rfl, rfl⟩
  · intro d _ y hy
    let x : Raw p := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
    exact ⟨x, (rows d x).mpr hy, rfl, rfl⟩

end
end Schedule75
#print axioms Schedule75.strictP0075
