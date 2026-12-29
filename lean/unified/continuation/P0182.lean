import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace RoutingProof

noncomputable section

open WholeReference
open scoped BigOperators

variable {n : Nat}

private def realBit (b : Bool) : ℝ := if b then 1 else 0

private def onArcs (d : Input n) (x : Plan n) : Prop :=
  ∀ u v, x.take u v = true → d.arc u v = true

private def realOut (x : Plan n) (u : Vertex n) : ℝ :=
  ∑ v, realBit (x.take u v)

private def realIn (x : Plan n) (v : Vertex n) : ℝ :=
  ∑ u, realBit (x.take u v)

private def realCut (x : Plan n) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, ∑ v : Vertex n,
    if v ∈ s.image customer then 0 else realBit (x.take (customer i) v)

private abbrev Packed (d : Input n) :=
  ({e : Vertex n × Vertex n // d.arc e.1 e.2 = true} → Bool) ×
  ((Vertex n → ℝ) × ({v : Vertex n // v ≠ finish n} → ℝ))

section Candidate

open Classical
attribute [local instance] Classical.propDecidable

private def expandPlan (d : Input n) (y : Packed d) : Plan n :=
  ⟨fun u v => if h : d.arc u v = true then y.1 ⟨(u, v), h⟩ else false,
   y.2.1,
   fun v => if h : v ≠ finish n then y.2.2 ⟨v, h⟩ else 0⟩

private def storePlan (d : Input n) (x : Plan n) : Packed d :=
  ⟨fun e => x.take e.val.1 e.val.2,
   x.time,
   fun v => x.wait v.val⟩

private def testBit (b : Bool) : ℝ :=
  if b = true then 1 else 0

private def arcTerm (d : Input n) (x : Plan n) (u v : Vertex n) : Nat :=
  if d.arc u v = true ∧ x.take u v = true then 1 else 0

private def natOut (d : Input n) (x : Plan n) (u : Vertex n) : Nat :=
  ∑ v, arcTerm d x u v

private def natIn (d : Input n) (x : Plan n) (v : Vertex n) : Nat :=
  ∑ u, arcTerm d x u v

private def crossTerm (d : Input n) (x : Plan n) (s : Finset (Fin n))
    (u v : Vertex n) : Nat :=
  if d.arc u v = true ∧ x.take u v = true ∧
      ¬ (∃ j : Fin n, j ∈ s ∧ customer j = v)
  then 1 else 0

private def natCut (d : Input n) (x : Plan n) (s : Finset (Fin n)) : Nat :=
  ∑ i ∈ s, ∑ v : Vertex n, crossTerm d x s (customer i) v

private def tests (d : Input n) (x : Plan n) : Prop :=
  (∀ i : Fin n, natOut d x (customer i) = 1) ∧
  (∀ i : Fin n, natIn d x (customer i) = natOut d x (customer i)) ∧
  ((∑ i, d.demand i) / d.capacity ≤ (natOut d x (start n) : ℝ) ∧
    natOut d x (start n) ≤ d.fleet) ∧
  (∀ s : Finset (Fin n), s.card > 0 →
    (∑ i ∈ s, d.demand i) / d.capacity ≤ (natCut d x s : ℝ)) ∧
  (∀ v, d.earliest v ≤ x.time v ∧ x.time v ≤ d.latest v) ∧
  ∀ u v, d.arc u v = true →
    x.time u + x.wait u + d.distance u v / d.speed u v - x.time v ≤
      d.allowance u v * (1 - testBit (x.take u v))

private def fee (d : Input n) (x : Plan n) : ℝ :=
  ∑ u, ∑ v,
    if d.arc u v = true then d.energy u v * testBit (x.take u v) else 0

private theorem packedTests (d : Input n) (y : Packed d) :
    (submitted n).feasible d y ↔
      (∀ v, 0 ≤ y.2.2 v) ∧ tests d (expandPlan d y) := by
  rfl

private theorem packedObserve (d : Input n) (y : Packed d) :
    (submitted n).observe d y = expandPlan d y := by
  rfl

private theorem packedFee (d : Input n) (y : Packed d) :
    (submitted n).value d y = fee d (expandPlan d y) := by
  rfl

private theorem expandedArcs (d : Input n) (y : Packed d) :
    onArcs d (expandPlan d y) := by
  intro u v ht
  by_cases ha : d.arc u v = true
  · exact ha
  · have hf : (expandPlan d y).take u v = false := by
      simp only [expandPlan, dif_neg ha]
    rw [hf] at ht
    cases ht

private theorem zeroAtFinish (d : Input n) (y : Packed d) :
    (expandPlan d y).wait (finish n) = 0 := by
  have h : ¬ (finish n ≠ finish n) := fun hn => hn rfl
  simp only [expandPlan, dif_neg h]

private theorem liveWait (d : Input n) (y : Packed d) (v : Vertex n)
    (h : v ≠ finish n) :
    (expandPlan d y).wait v = y.2.2 ⟨v, h⟩ := by
  simp only [expandPlan, dif_pos h]

private theorem liveTake (d : Input n) (y : Packed d) (u v : Vertex n)
    (h : d.arc u v = true) :
    (expandPlan d y).take u v = y.1 ⟨(u, v), h⟩ := by
  simp only [expandPlan, dif_pos h]

end Candidate

private theorem omitted {d : Input n} {x : Plan n} (hs : onArcs d x)
    (u v : Vertex n) (ha : d.arc u v ≠ true) :
    x.take u v = false := by
  cases ht : x.take u v with
  | false => rfl
  | true => exact False.elim (ha (hs u v ht))

-- The compact representation removes only non-arcs and the fixed return-depot wait.
private theorem reconstruct (d : Input n) (x : Plan n)
    (hs : onArcs d x) (hz : x.wait (finish n) = 0) :
    expandPlan d (storePlan d x) = x := by
  have ht : (expandPlan d (storePlan d x)).take = x.take := by
    funext u v
    by_cases ha : d.arc u v = true
    · exact liveTake d (storePlan d x) u v ha
    · exact (omitted (expandedArcs d (storePlan d x)) u v ha).trans
        (omitted hs u v ha).symm
  have hw : (expandPlan d (storePlan d x)).wait = x.wait := by
    funext v
    by_cases hv : v = finish n
    · subst v
      exact (zeroAtFinish d (storePlan d x)).trans hz.symm
    · exact liveWait d (storePlan d x) v hv
  calc
    expandPlan d (storePlan d x) =
        (⟨(expandPlan d (storePlan d x)).take, x.time,
          (expandPlan d (storePlan d x)).wait⟩ : Plan n) := rfl
    _ = x := by rw [ht, hw]

private theorem testBit_eq (b : Bool) : testBit b = realBit b := by
  unfold testBit realBit
  by_cases h : b = true
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem castSum {α : Type} (s : Finset α)
    (f : α → Nat) (g : α → ℝ) (h : ∀ a, (f a : ℝ) = g a) :
    ((∑ a ∈ s, f a : Nat) : ℝ) = ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Nat.cast_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Nat.cast_add, h a, ih]

private theorem castTerm {d : Input n} {x : Plan n} (hs : onArcs d x)
    (u v : Vertex n) :
    (arcTerm d x u v : ℝ) = realBit (x.take u v) := by
  unfold arcTerm realBit
  by_cases ht : x.take u v = true
  · have ha : d.arc u v = true ∧ x.take u v = true :=
      ⟨hs u v ht, ht⟩
    simp only [if_pos ha, if_pos ht, Nat.cast_one]
  · have ha : ¬ (d.arc u v = true ∧ x.take u v = true) :=
      fun h => ht h.2
    simp only [if_neg ha, if_neg ht, Nat.cast_zero]

private theorem castOut {d : Input n} {x : Plan n} (hs : onArcs d x)
    (u : Vertex n) :
    (natOut d x u : ℝ) = realOut x u := by
  unfold natOut realOut
  apply castSum
  exact fun v => castTerm hs u v

private theorem castIn {d : Input n} {x : Plan n} (hs : onArcs d x)
    (v : Vertex n) :
    (natIn d x v : ℝ) = realIn x v := by
  unfold natIn realIn
  apply castSum
  exact fun u => castTerm hs u v

private theorem castCross {d : Input n} {x : Plan n} (hs : onArcs d x)
    (s : Finset (Fin n)) (u v : Vertex n) :
    (crossTerm d x s u v : ℝ) =
      if v ∈ s.image customer then 0 else realBit (x.take u v) := by
  classical
  unfold crossTerm
  by_cases hm : v ∈ s.image customer
  · have he : ∃ j : Fin n, j ∈ s ∧ customer j = v :=
      Finset.mem_image.mp hm
    have hn : ¬ (d.arc u v = true ∧ x.take u v = true ∧
        ¬ (∃ j : Fin n, j ∈ s ∧ customer j = v)) :=
      fun h => h.2.2 he
    simp only [if_neg hn, if_pos hm, Nat.cast_zero]
  · have he : ¬ (∃ j : Fin n, j ∈ s ∧ customer j = v) :=
      fun h => hm (Finset.mem_image.mpr h)
    rw [if_neg hm, ← castTerm hs u v]
    unfold arcTerm
    by_cases ha : d.arc u v = true ∧ x.take u v = true
    · have hp : d.arc u v = true ∧ x.take u v = true ∧
          ¬ (∃ j : Fin n, j ∈ s ∧ customer j = v) :=
        ⟨ha.1, ha.2, he⟩
      simp only [if_pos hp, if_pos ha]
    · have hn : ¬ (d.arc u v = true ∧ x.take u v = true ∧
          ¬ (∃ j : Fin n, j ∈ s ∧ customer j = v)) :=
        fun h => ha ⟨h.1, h.2.1⟩
      simp only [if_neg hn, if_neg ha]

private theorem castCut {d : Input n} {x : Plan n} (hs : onArcs d x)
    (s : Finset (Fin n)) :
    (natCut d x s : ℝ) = realCut x s := by
  unfold natCut realCut
  apply castSum
  intro i
  apply castSum
  exact fun v => castCross hs s (customer i) v

private theorem packedCost (d : Input n) (y : Packed d) :
    (submitted n).value d y = (model n).value d (expandPlan d y) := by
  rw [packedFee]
  change fee d (expandPlan d y) =
    ∑ u, ∑ v, d.energy u v * realBit ((expandPlan d y).take u v)
  unfold fee
  refine Finset.sum_congr rfl ?_
  intro u hu
  refine Finset.sum_congr rfl ?_
  intro v hv
  by_cases ha : d.arc u v = true
  · simp only [if_pos ha, testBit_eq]
  · have ht := omitted (expandedArcs d y) u v ha
    have hz : realBit false = 0 := rfl
    simp only [if_neg ha, ht, hz, mul_zero]

-- Positive capacity converts both demand bounds, and the cast sums preserve every count.
private theorem refTests {d : Input n} {x : Plan n}
    (hd : legal d) (hs : onArcs d x) :
    feasible d x ↔
      (∀ v, 0 ≤ x.wait v) ∧ x.wait (finish n) = 0 ∧ tests d x := by
  change (onArcs d x ∧
    (∑ i, d.demand i) ≤ d.capacity * realOut x (start n) ∧
    realOut x (start n) ≤ (d.fleet : ℝ) ∧
    (∀ i : Fin n, realOut x (customer i) = 1 ∧
      realOut x (customer i) = realIn x (customer i)) ∧
    (∀ s : Finset (Fin n), s.Nonempty →
      (∑ i ∈ s, d.demand i) ≤ d.capacity * realCut x s) ∧
    (∀ v, d.earliest v ≤ x.time v ∧ x.time v ≤ d.latest v ∧ 0 ≤ x.wait v) ∧
    x.wait (finish n) = 0 ∧
    ∀ u v, d.arc u v = true →
      x.time u + x.wait u + d.distance u v / d.speed u v - x.time v ≤
        (1 - realBit (x.take u v)) * d.allowance u v) ↔ _
  have hone (i : Fin n) :
      natOut d x (customer i) = 1 ↔ realOut x (customer i) = 1 := by
    calc
      natOut d x (customer i) = 1 ↔
          (natOut d x (customer i) : ℝ) = ((1 : Nat) : ℝ) := by
            rw [Nat.cast_inj]
      _ ↔ realOut x (customer i) = 1 := by
            rw [castOut hs, Nat.cast_one]
  have hflow (i : Fin n) :
      natIn d x (customer i) = natOut d x (customer i) ↔
        realOut x (customer i) = realIn x (customer i) := by
    rw [← castOut hs, ← castIn hs, Nat.cast_inj]
    exact eq_comm
  have hlo :
      (∑ i, d.demand i) / d.capacity ≤ (natOut d x (start n) : ℝ) ↔
        (∑ i, d.demand i) ≤ d.capacity * realOut x (start n) := by
    rw [castOut hs, div_le_iff hd.1, mul_comm (realOut x (start n)) d.capacity]
  have hhi :
      natOut d x (start n) ≤ d.fleet ↔
        realOut x (start n) ≤ (d.fleet : ℝ) := by
    rw [← castOut hs, Nat.cast_le]
  have hcut (s : Finset (Fin n)) :
      (∑ i ∈ s, d.demand i) / d.capacity ≤ (natCut d x s : ℝ) ↔
        (∑ i ∈ s, d.demand i) ≤ d.capacity * realCut x s := by
    rw [castCut hs, div_le_iff hd.1, mul_comm (realCut x s) d.capacity]
  have htime (u v : Vertex n) :
      d.allowance u v * (1 - testBit (x.take u v)) =
        (1 - realBit (x.take u v)) * d.allowance u v := by
    rw [testBit_eq, mul_comm (d.allowance u v)]
  constructor
  · rintro ⟨_, hl, hu, hc, hk, ht, hz, ha⟩
    refine ⟨fun v => (ht v).2.2, hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i => (hone i).mpr (hc i).1
    · exact fun i => (hflow i).mpr (hc i).2
    · exact ⟨hlo.mpr hl, hhi.mpr hu⟩
    · exact fun s h => (hcut s).mpr (hk s (Finset.card_pos.mp h))
    · exact fun v => ⟨(ht v).1, (ht v).2.1⟩
    · intro u v huv
      rw [htime u v]
      exact ha u v huv
  · rintro ⟨hw, hz, ho, hf, ⟨hl, hu⟩, hk, ht, ha⟩
    refine ⟨hs, hlo.mp hl, hhi.mp hu, ?_, ?_, ?_, hz, ?_⟩
    · exact fun i => ⟨(hone i).mp (ho i), (hflow i).mp (hf i)⟩
    · exact fun s h => (hcut s).mp (hk s (Finset.card_pos.mpr h))
    · exact fun v => ⟨(ht v).1, (ht v).2, hw v⟩
    · intro u v huv
      rw [← htime u v]
      exact ha u v huv

theorem forward (n : Nat) :
    PlanGraph.TransfersOn (model n).accepts (model n) (submitted n) := by
  intro d hd x hx
  change legal d at hd
  change Plan n at x
  change feasible d x at hx
  have hs : onArcs d x := hx.1
  obtain ⟨hw, hz, ht⟩ := (refTests hd hs).mp hx
  have he := reconstruct d x hs hz
  refine ⟨storePlan d x, (packedTests d (storePlan d x)).mpr ?_,
    (packedObserve d (storePlan d x)).trans he, ?_⟩
  · refine ⟨fun v => hw v.val, ?_⟩
    rw [he]
    exact ht
  · exact (packedCost d (storePlan d x)).trans
      (congrArg ((model n).value d) he)

theorem backward (n : Nat) :
    PlanGraph.TransfersOn (model n).accepts (submitted n) (model n) := by
  intro d hd y hy
  change legal d at hd
  change Packed d at y
  obtain ⟨hw, ht⟩ := (packedTests d y).mp hy
  have hz := zeroAtFinish d y
  have hs := expandedArcs d y
  refine ⟨expandPlan d y, (refTests hd hs).mpr ⟨?_, hz, ht⟩,
    (packedObserve d y).symm, (packedCost d y).symm⟩
  intro v
  by_cases hv : v = finish n
  · subst v
    exact le_of_eq hz.symm
  · rw [liveWait d y v hv]
    exact hw ⟨v, hv⟩

end

end RoutingProof

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  exact PlanGraph.equivalentOfTransfers rfl
    (RoutingProof.forward p) (RoutingProof.backward p)

#print axioms verified
