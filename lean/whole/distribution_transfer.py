"""Kernel-checked identity transfer for distribution models."""

_HELPERS = r"""
open scoped BigOperators
namespace OrtopiaDistribution
def bit (b : Bool) : ℝ := if b then 1 else 0

theorem castBit (b : Bool) :
    ((↑(if b = true then 1 else 0 : ℕ)) : ℝ) = bit b := by
  cases b <;> simp [bit]

theorem one {n : ℕ} (f : Fin n → Bool) :
    (∑ i, (if f i = true then 1 else 0 : ℕ)) = 1 ↔ (∑ i, bit (f i)) = 1 := by
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_sum, Nat.cast_one]
  simp only [castBit]

theorem matchAll {n : ℕ} (b : Bool) (l : Fin n → Bool) :
    (n : ℝ) * bit b ≤ (∑ i, bit (l i)) ↔
    ∀ i, (if b = true then 1 else 0 : ℕ) ≤ (if l i = true then 1 else 0 : ℕ) := by
  have total : (∑ _ : Fin n, (1 : ℝ)) = n := by simp
  cases b with
  | false =>
    constructor
    · intro _ i
      simp
    · intro _
      rw [show bit false = 0 by rfl, mul_zero]
      exact Finset.sum_nonneg (fun i _ => by cases h : l i <;> simp [bit])
  | true =>
    rw [show bit true = 1 by rfl, mul_one, ← total]
    have bound : ∀ i ∈ Finset.univ, bit (l i) ≤ (1 : ℝ) := by
      intro i _
      cases h : l i <;> simp [bit]
    constructor
    · intro h i
      have e := (Finset.sum_eq_sum_iff_of_le bound).mp
        (le_antisymm (Finset.sum_le_sum bound) h) i (Finset.mem_univ i)
      cases hl : l i <;> simp [hl, bit] at e ⊢
    · intro h
      apply Finset.sum_le_sum
      intro i _
      have hi := h i
      cases hl : l i <;> simp [hl, bit] at hi ⊢

theorem prob {n : ℕ} (a : Fin n → ℝ) (h : (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1)
    (b : Bool) (i : Fin n) : 0 ≤ bit b * a i ∧ bit b * a i ≤ 1 := by
  have hi : a i ≤ 1 := h.2 ▸ Finset.single_le_sum (f := a)
    (fun j _ => h.1 j) (Finset.mem_univ i)
  cases b <;> simp [bit, hi, h.1 i]
end OrtopiaDistribution
open OrtopiaDistribution
"""

_PROBE = r"""  | ortopia_try 900000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · have sale := hd.2 x hx.1
        obtain ⟨⟨cap, lvl, dist, rel, inv⟩, mc⟩ := hx
        simp only [submitted, castBit]
        refine ⟨⟨fun i f => (lvl i f).2.1, ?_⟩, ?_, ?_, cap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j s
          have a := (inv i j s).2.2.2
          have c := mc i j s
          exact ⟨a.2.2, a.1, a.2.1, c.1.1, c.2.1⟩
        · exact fun i f => (one (x.level i f)).mpr (lvl i f).1
        · intro i f
          simp_rw [min_comm (d.upper i f _) (d.facilityBound f)]
          exact (lvl i f).2.2
        · exact fun i => (one (x.distribution i)).mpr (dist i)
        · exact fun i f j => (matchAll (x.distribution i j)
            (fun t => x.level i t (d.required i t j))).mp (rel i j) f
        · exact fun i j s => prob _ (hd.1 i j) _ s
        · exact fun i j s => (inv i j s).1
        · exact fun i j s => ⟨(inv i j s).2.1, sale i j s, (inv i j s).2.2.1⟩
        · exact fun i j s => (mc i j s).1.2
        · exact fun i j s => (mc i j s).2.2
      · exact (sub_eq_add_neg _ _).trans (add_comm _ _)
    · intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [submitted, castBit] at hx
        obtain ⟨⟨prod, dom⟩, lvl, bound, cap, dist, rel, _, inv, sale, full, disc⟩ := hx
        refine ⟨⟨cap, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro i f
          have b := bound i f
          simp_rw [min_comm (d.upper i f _) (d.facilityBound f)] at b
          exact ⟨(one (x.level i f)).mp (lvl i f), prod i f, b⟩
        · exact fun i => (one (x.distribution i)).mp (dist i)
        · exact fun i j => (matchAll (x.distribution i j)
            (fun t => x.level i t (d.required i t j))).mpr (fun f => rel i f j)
        · intro i j s
          have a := dom i j s
          exact ⟨inv i j s, (sale i j s).1, (sale i j s).2.2, a.2.1, a.2.2.1, a.1⟩
        · intro i j s
          have c := (dom i j s).2.2.2
          exact ⟨⟨c.1, full i j s⟩, ⟨c.2, disc i j s⟩⟩
      · exact ((sub_eq_add_neg _ _).trans (add_comm _ _)).symm
"""


def alternatives(pid):
    if pid == "P0006":
        return ("Mathlib.Algebra.Order.BigOperators.Group.Finset",), _HELPERS, _PROBE
    return (), "", ""

