import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section
open scoped BigOperators

namespace SingleRequest

open WholeReference

private abbrev spec : Parameter := ⟨1, 1⟩
private abbrev Node := N spec

private def startP : Node := .inl 0
private def endP : Node := .inl 1
private def startD : Node := .inl 2
private def endD : Node := .inl 3
private def board : Node := .inr (0, false)
private def alight : Node := .inr (0, true)

-- One zero-demand request travels on two legs with zero travel and handling times.
private def Edge (i j : Node) : Prop :=
  (i = startP ∧ j = board) ∨
  (i = board ∧ j = endP) ∨
  (i = startD ∧ j = alight) ∨
  (i = alight ∧ j = endD)

private def road (i j : Node) : Bool := by
  classical
  exact if Edge i j then true else false

private def weight (i j : Node) : ℝ :=
  if road i j = true then 1 else 0

private def data : Input spec where
  arc := road
  time := fun _ _ => 0
  cost := fun _ _ _ => 0
  people := fun _ => 0
  cap := fun _ => 0
  early := fun _ => 0
  late := fun _ => 0
  legLimit := fun _ => 0
  rideLimit := 0
  fixedHandling := 0
  perPassenger := 0
  threshold := 0
  crowdFactor := 0
  bigM := 1

private def trip : Plan spec where
  takes := fun i j _ => road i j
  unload := fun _ _ => false
  reload := fun _ _ => false
  anyUnload := fun _ => false
  anyReload := fun _ => false
  actual := fun _ _ => 0
  perceived := fun _ _ => 0
  load := fun _ _ => 0
  doneUnloading := fun _ => 0
  ready := fun _ => 0
  available := fun _ => 0
  ride := fun _ => 0
  unifiedActual := fun _ => 0
  unifiedPerceived := fun _ => 0
  loadSlack := fun _ _ _ => 0
  timeSlack := fun _ _ _ => 0
  actualLink := fun _ _ _ => 0
  perceivedLink := fun _ _ _ => 0
  excess := fun _ _ => 0
  side := fun _ _ => true
  factor := fun _ _ => 1

private theorem onlyIndex : ∀ i : Fin 1, i = 0 := by
  decide

private theorem sumOne (f : Fin 1 → ℝ) :
    (∑ k : Fin 1, f k) = f 0 := by
  refine Finset.sum_eq_single (0 : Fin 1) ?_ ?_
  · intro k _ hk
    exact False.elim (hk (onlyIndex k))
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private theorem roadTrue (i j : Node) :
    road i j = true ↔ Edge i j := by
  unfold road
  by_cases h : Edge i j <;> simp [h]

private theorem roadFalse (i j : Node) (h : ¬ Edge i j) :
    road i j = false := by
  unfold road
  exact if_neg h

private theorem weightOn (i j : Node) (h : Edge i j) :
    weight i j = 1 := by
  exact if_pos ((roadTrue i j).mpr h)

private theorem weightOff (i j : Node) (h : ¬ Edge i j) :
    weight i j = 0 := by
  exact if_neg (fun e => h ((roadTrue i j).mp e))

private theorem outStartP (j : Node) :
    Edge startP j ↔ j = board := by
  simp [Edge, startP, startD, board, alight,
    show (0 : Fin 4) ≠ 2 by decide]

private theorem outStartD (j : Node) :
    Edge startD j ↔ j = alight := by
  simp [Edge, startP, startD, board, alight,
    show (2 : Fin 4) ≠ 0 by decide]

private theorem outBoard (j : Node) :
    Edge board j ↔ j = endP := by
  simp [Edge, startP, startD, board, alight]

private theorem outAlight (j : Node) :
    Edge alight j ↔ j = endD := by
  simp [Edge, startP, startD, board, alight]

private theorem inEndP (i : Node) :
    Edge i endP ↔ i = board := by
  simp [Edge, endP, endD, board, alight,
    show (1 : Fin 4) ≠ 3 by decide]

private theorem inEndD (i : Node) :
    Edge i endD ↔ i = alight := by
  simp [Edge, endP, endD, board, alight,
    show (3 : Fin 4) ≠ 1 by decide]

private theorem inBoard (i : Node) :
    Edge i board ↔ i = startP := by
  simp [Edge, endP, endD, board, alight]

private theorem inAlight (i : Node) :
    Edge i alight ↔ i = startD := by
  simp [Edge, endP, endD, board, alight]

private theorem row (i j : Node) (h : ∀ n, Edge i n ↔ n = j) :
    (∑ n : Node, weight i n) = 1 := by
  rw [Finset.sum_eq_single j]
  · exact weightOn i j ((h j).mpr rfl)
  · intro n _ hn
    exact weightOff i n (fun e => hn ((h n).mp e))
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

private theorem column (i j : Node) (h : ∀ n, Edge n j ↔ n = i) :
    (∑ n : Node, weight n j) = 1 := by
  rw [Finset.sum_eq_single i]
  · exact weightOn i j ((h i).mpr rfl)
  · intro n _ hn
    exact weightOff n j (fun e => hn ((h n).mp e))
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

private theorem zeroLoad (b : Bool) :
    (∑ r : I spec, (0 : ℝ) *
      (∑ j : Node, weight (.inr (r, b)) j)) = 0 := by
  simp only [zero_mul, Finset.sum_const_zero]

private theorem zeroBound (i j : Node) (h : road i j = true) :
    -(1 * (1 - weight i j)) ≤ (0 : ℝ) ∧
      (0 : ℝ) ≤ 1 * (1 - weight i j) := by
  rw [weight, if_pos h]
  norm_num

private theorem accepted : (model spec).accepts data := by
  refine ⟨zero_lt_one, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro i j h
    have he : Edge i j := (roadTrue i j).mp h
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
  · apply roadFalse startP endP
    rw [outStartP]
    decide
  · apply roadFalse startD endD
    rw [outStartD]
    decide

private theorem feasible : (model spec).feasible data trip := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, b⟩
      have hr : r = 0 := onlyIndex r
      subst r
      change (∑ k : Fin 1, ∑ j : Node, weight (.inr (0, b)) j) = 1
      rw [sumOne]
      cases b
      · exact row board endP outBoard
      · exact row alight endD outAlight
    · intro k
      refine ⟨(zeroLoad false).le, (zeroLoad true).le,
        row startP board outStartP, column board endP inEndP,
        row startD alight outStartD, column alight endD inEndD, ?_⟩
      rintro ⟨r, b⟩
      have hr : r = 0 := onlyIndex r
      subst r
      cases b
      · exact (row board endP outBoard).trans
          (column startP board inBoard).symm
      · exact (row alight endD outAlight).trans
          (column startD alight inAlight).symm
    · intro i k
      change
        (0 : ℝ) + (∑ j : Node,
          max (0 : ℝ) (0 - 0 + 0) * weight j (.inr i)) ≤ 0 ∧
        (0 : ℝ) ≤ 0 + (∑ j : Node,
          max (0 : ℝ) (0 - 0 + 0) * weight (.inr i) j)
      simp
  · refine ⟨?_, ?_⟩
    · intro r k
      have hr : r = 0 := onlyIndex r
      subst r
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (0 : ℝ) - 0 = _
        rw [sub_self]
        symm
        apply sub_eq_zero.mpr
        trans (1 : ℝ)
        · rw [Finset.sum_eq_single endP]
          · exact weightOn board endP ((outBoard endP).mpr rfl)
          · intro j _ hj
            split
            · exact weightOff board j (fun e => hj ((outBoard j).mp e))
            · rfl
          · intro hn
            exact False.elim (hn (Finset.mem_univ _))
        · symm
          rw [Finset.sum_eq_single endD]
          · exact weightOn alight endD ((outAlight endD).mpr rfl)
          · intro j _ hj
            split
            · exact weightOff alight j (fun e => hj ((outAlight j).mp e))
            · rfl
          · intro hn
            exact False.elim (hn (Finset.mem_univ _))
      · change (0 : ℝ) + 0 ≤ 1
        norm_num
      · change (0 : ℝ) - 1 * (1 - 0) ≤ 0
        norm_num
      · change (0 : ℝ) - 1 * (1 - 0) ≤ 0
        norm_num
    · intro k
      change
        (∑ r : I spec, (0 : ℝ)) / 1 ≤ 0 ∧
        (0 : ℝ) ≤ (∑ r : I spec, (0 : ℝ)) ∧
        (∑ r : I spec, (0 : ℝ)) / 1 ≤ 0 ∧
        (0 : ℝ) ≤ (∑ r : I spec, (0 : ℝ)) ∧
        (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
        (0 : ℝ) = 0 + 0 * 0 + 0 * (∑ r : I spec, (0 : ℝ) * 0) ∧
        (0 : ℝ) = 0 + 0 * 0 + 0 * (∑ r : I spec, (0 : ℝ) * 0) ∧
        (0 : ℝ) - 0 ≤ 0 ∧ (0 : ℝ) - 0 ≤ 0
      simp
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i k
      refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, le_rfl, ?_,
        le_rfl, le_rfl, le_rfl, le_rfl⟩
      · change (0 : ℝ) - 0 * 0 ≤ 0
        norm_num
      · change (0 : ℝ) ≤ 0 - 0 * 0 + 1 * 1
        norm_num
      · change (0 : ℝ) ≤ 1 * (1 - 1)
        norm_num
      · change (1 : ℝ) = 1 + 0 * 0
        norm_num
    · intro k
      refine ⟨rfl, (zeroLoad true).symm, rfl, ?_⟩
      change (0 : ℝ) = 0 + (0 - 0)
      norm_num
    · intro i j k hij
      refine ⟨?_, zeroBound i j hij, ?_, ?_, zeroBound i j hij, ?_⟩
      · change (0 : ℝ) + 0 - 1 * (1 - weight i j) ≤ 0
        have h : weight i j = 1 :=
          weightOn i j ((roadTrue i j).mp hij)
        rw [h]
        norm_num
      · intro _
        rcases j with b | ⟨r, b⟩
        · exact (rfl : (0 : ℝ) + 0 = 0 + 0)
        · exact (rfl : (0 : ℝ) + 0 = 0 + 0)
      · intro _
        rcases j with b | ⟨r, b⟩
        · change (0 : ℝ) + 0 = 0 - 0
          norm_num
        · change (0 : ℝ) + 0 = 0 - 0
          norm_num
      · change (0 : ℝ) + 0 = 0 + (0 - 0) + 0 * 1 - 0
        norm_num
    · intro r
      refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
      change (0 : ℝ) = 0 - 0
      norm_num
    · intro j
      refine ⟨le_rfl, le_rfl, ?_⟩
      intro i k hij
      exact ⟨zeroBound i (.inr j) hij, zeroBound i (.inr j) hij,
        zero_add (0 : ℝ), zero_add (0 : ℝ)⟩
  · intro i j k h
    exact ⟨h, rfl, rfl⟩
  · intro i j k h
    exact ⟨rfl, rfl⟩

-- The submitted parity filter forces the drop-off side flag to false on this public plan.
private theorem different :
    ¬ PlanGraph.Equivalent (model spec) (submitted spec) := by
  refine PlanGraph.refOnly (a := model spec) (b := submitted spec)
    data trip accepted feasible ?_
  rintro ⟨y, hy, hplan, _⟩
  change y = trip at hplan
  subst y
  have h := hy.2.1 (0 : K spec) alight
  have hoff := h (by
    rintro (⟨b, hb⟩ | ⟨i, hi⟩)
    · simp [alight] at hb
    · have heven : ∃ n : Nat, i.val = n + n := by
        refine ⟨0, ?_⟩
        have hi0 : i = 0 := onlyIndex i
        rw [hi0]
        rfl
      rw [if_pos heven] at hi
      simp [alight] at hi)
  have impossible : true = false := hoff.2.2.2.2.1
  cases impossible

end SingleRequest

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact SingleRequest.different (h SingleRequest.spec)

#print axioms verified
