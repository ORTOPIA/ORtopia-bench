import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 3000000

open scoped BigOperators

namespace P0322Proof

open WholeReference

private theorem supportedSum {α M : Type} [Fintype α] [AddCommMonoid M]
    (s : Finset α) (f : α → M) (h : ∀ i, i ∉ s → f i = 0) :
    (∑ i, f i) = ∑ i ∈ s, f i := by
  exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => h i hi)).symm

-- Zero extension identifies the unrestricted sums with the reference sums.
private theorem maskedSum {α : Type} [Fintype α]
    (s : Finset α) (f : α → ℝ) (dec : ∀ i : α, Decidable (i ∈ s)) :
    (∑ i, @ite ℝ (i ∈ s) (dec i) (f i) 0) = ∑ i ∈ s, f i := by
  let g : α → ℝ := fun i => @ite ℝ (i ∈ s) (dec i) (f i) 0
  have hz : ∀ i, i ∉ s → g i = 0 := by
    intro i hi
    letI : Decidable (i ∈ s) := dec i
    exact if_neg hi
  have he : ∀ i ∈ s, g i = f i := by
    intro i hi
    letI : Decidable (i ∈ s) := dec i
    exact if_pos hi
  exact (supportedSum s g hz).trans (Finset.sum_congr rfl he)

private theorem unionSum {n : ℕ} (s t : Finset (Fin n)) (f : Fin n → ℕ)
    (dec : ∀ i : Fin n, Decidable (i ∈ s ∨ i ∈ t)) :
    (∑ i, @ite ℕ (i ∈ s ∨ i ∈ t) (dec i) (f i) 0) =
      ∑ i ∈ s ∪ t, f i := by
  let g : Fin n → ℕ :=
    fun i => @ite ℕ (i ∈ s ∨ i ∈ t) (dec i) (f i) 0
  have hz : ∀ i, i ∉ s ∪ t → g i = 0 := by
    intro i hi
    letI : Decidable (i ∈ s ∨ i ∈ t) := dec i
    have hn : ¬ (i ∈ s ∨ i ∈ t) :=
      fun h => hi (Finset.mem_union.mpr h)
    exact if_neg hn
  have he : ∀ i ∈ s ∪ t, g i = f i := by
    intro i hi
    letI : Decidable (i ∈ s ∨ i ∈ t) := dec i
    exact if_pos (Finset.mem_union.mp hi)
  exact (supportedSum (s ∪ t) g hz).trans (Finset.sum_congr rfl he)

private theorem weightedSum {α : Type} (s : Finset α) (f : α → ℕ) (r : ℝ) :
    r * (((∑ i ∈ s, f i) : ℕ) : ℝ) = ∑ i ∈ s, r * (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Nat.cast_zero, mul_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add, mul_add, ih]

private theorem castSum {α : Type} (s : Finset α) (f : α → ℕ) :
    (((∑ i ∈ s, f i) : ℕ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  simpa only [one_mul] using weightedSum s f 1

private theorem positivePart (z : ℝ) :
    z - min z 0 = max z 0 := by
  rcases le_total z 0 with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self]
  · rw [min_eq_right h, max_eq_left h, sub_zero]

private theorem arcFalse (b : Bool) :
    (¬ b = true) ↔ b = false := by
  cases b <;> decide

private theorem natBalance (m n : ℕ) :
    (m : ℝ) - (n : ℝ) = 0 ↔ m = n := by
  rw [sub_eq_zero, Nat.cast_inj]

-- Both objectives sum the same weighted traversals in different orders.
theorem cost {p : Parameter} (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  change
    (∑ i, ∑ j, d.distance i j * (((∑ v, x.traversals v i j) : ℕ) : ℝ)) =
      ∑ v, ∑ i, ∑ j, d.distance i j * (x.traversals v i j : ℝ)
  simp only [weightedSum]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem constraints {p : Parameter} (d : Input p)
    (hd : ∀ i, d.arc i i = false) (x : Plan p) :
    WholeReference.feasible d x ↔ (submitted p).feasible d x := by
  simp only [WholeReference.feasible, submitted, arcFalse, maskedSum,
    unionSum, positivePart, natBalance]
  constructor
  · rintro ⟨hdel, hzero, hmat, huns, hneed, hsrc, hhosp, hsupply,
      hshort, hcap, hbal, hdep⟩
    have cap : ∀ i j,
        (∑ a, x.delivered a i j) ≤
          (∑ v, d.freightCapacity v * (x.traversals v i j : ℝ)) ∧
        (x.evacuated i j : ℝ) ≤
          ∑ v, d.patientCapacity v * (x.traversals v i j : ℝ) := by
      intro i j
      cases h : d.arc i j with
      | false =>
        obtain ⟨he, hg, ht⟩ := hzero i j h
        simp only [he, hg, ht, Nat.cast_zero, mul_zero,
          Finset.sum_const_zero, le_refl, and_self]
      | true =>
        exact hcap i j h
    refine ⟨
      fun a i j hij => (hzero i j hij).2.1 a,
      fun i j hij => (hzero i j hij).1,
      fun i j v hij => (hzero i j hij).2.2 v,
      fun a i => (hzero i i (hd i)).2.1 a,
      fun i => (hzero i i (hd i)).1,
      fun v i => (hzero i i (hd i)).2.2 v,
      fun a i hi => (hneed i hi).1 a,
      ?_, ?_, ?_, ?_, ?_, ?_,
      fun i j => (cap i j).1,
      fun i j => (cap i j).2,
      fun i v hi => hbal v i hi,
      ?_,
      hdel,
      fun a i => (hmat a i).1,
      fun i => (huns i).1,
      fun a i => (hmat a i).2.2.1,
      fun a i => (hmat a i).2.1,
      fun i => (huns i).2,
      fun a i => (hmat a i).2.2.2⟩
    · intro i hi
      simpa only [netPatients, castSum, neg_sub] using (hneed i hi).2
    · intro a i hi
      simpa only [netGoods, neg_sub] using hsrc i hi a
    · intro a
      rw [supportedSum d.sources (x.allocatedStock a)
        (fun i => (hmat a i).2.2.2)]
      exact (hsupply a).2
    · intro i hi
      simpa only [netPatients, castSum] using hhosp i hi
    · intro a
      exact (supportedSum d.affected (x.unmet a)
        (fun i => (hmat a i).2.1)).trans (hsupply a).1
    · exact (supportedSum d.affected x.unserved
        (fun i => (huns i).2)).trans hshort
    · intro v
      simpa only [castSum] using hdep v
  · rintro ⟨d0, e0, t0, _, _, _, goods, evac, src, stock, hosp,
      unmet, unserved, freight, patient, balance, departures,
      dpos, upos, rpos, spos, uz, rz, sz⟩
    refine ⟨
      dpos,
      fun i j h => ⟨e0 i j h, fun a => d0 a i j h, fun v => t0 i j v h⟩,
      fun a i => ⟨upos a i, uz a i, spos a i, sz a i⟩,
      fun i => ⟨rpos i, rz i⟩,
      ?_, ?_, ?_, ?_, ?_,
      fun i j _ => ⟨freight i j, patient i j⟩,
      fun v i hi => balance i v hi,
      ?_⟩
    · intro i hi
      refine ⟨fun a => goods a i hi, ?_⟩
      simpa only [netPatients, castSum, neg_sub] using evac i hi
    · intro i hi a
      simpa only [netGoods, neg_sub] using src a i hi
    · intro i hi
      simpa only [netPatients, castSum] using hosp i hi
    · intro a
      constructor
      · exact (supportedSum d.affected (x.unmet a) (uz a)).symm.trans (unmet a)
      · rw [← supportedSum d.sources (x.allocatedStock a) (sz a)]
        exact stock a
    · exact (supportedSum d.affected x.unserved rz).symm.trans unserved
    · intro v
      simpa only [castSum] using departures v

end P0322Proof

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers
    (a := WholeReference.model p) (b := submitted p) rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (P0322Proof.constraints d hd x).mp hx, rfl,
      P0322Proof.cost d x⟩
  · intro d hd x hx
    exact ⟨x, (P0322Proof.constraints d hd x).mpr hx, rfl,
      (P0322Proof.cost d x).symm⟩

#print axioms verified
