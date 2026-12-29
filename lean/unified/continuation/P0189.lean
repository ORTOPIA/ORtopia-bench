import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

open scoped BigOperators

namespace P0189Example

open WholeReference
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- One group drives directly to the terminal, with no drones or customers.
abbrev cfg : Parameter := ⟨1, 0, 0, 0⟩

def startNode : Node cfg := Sum.inl (depot cfg)
def endNode : Node cfg := Sum.inl (terminal cfg)

theorem endpoints_ne : depot cfg ≠ terminal cfg := by
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  exact Nat.zero_ne_one hv

theorem nodes_ne : startNode ≠ endNode := by
  intro h
  exact endpoints_ne (Sum.inl.inj h)

def roadChoice (i j : Road cfg) : Bool :=
  if i = depot cfg ∧ j = terminal cfg then true else false

def exInput : Input cfg where
  roadArc := roadChoice
  launch := fun _ _ => false
  land := fun _ _ => false
  roadTime := fun _ _ => 0
  airTime := fun _ _ => 0
  activationCost := 0
  drivingCost := 0
  flyingCost := 0
  waitingCost := 0
  demand := fun _ => 0
  capacity := -1
  due := fun _ => 0
  bigM := 0

def rankVal (n : Node cfg) : Nat :=
  if n = endNode then 1 else 0

def exRoute : Route cfg where
  truck := roadChoice
  drone := fun _ _ _ => false
  active := false
  clock := fun _ => 0
  truckOrder := rankVal
  droneOrder := fun _ _ => 0
  late := fun _ => 0
  early := fun _ => 0

def exPlan : Plan cfg := fun _ => exRoute

theorem exLegal : legal exInput := by
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, rfl, ?_,
    fun c => Fin.elim0 c⟩
  · change roadChoice (depot cfg) (terminal cfg) = true
    unfold roadChoice
    exact if_pos ⟨rfl, rfl⟩
  · intro i
    change roadChoice i i = false ∧
      roadChoice i (depot cfg) = false ∧
      roadChoice (terminal cfg) i = false
    unfold roadChoice
    exact ⟨if_neg (fun h => endpoints_ne (h.1.symm.trans h.2)),
      if_neg (fun h => endpoints_ne h.2),
      if_neg (fun h => endpoints_ne h.1.symm)⟩

def natFlag (b : Bool) : Nat := if b = true then 1 else 0

def roadFlag (n : Node cfg) : Nat :=
  if ∃ i : Road cfg, n = Sum.inl i then 1 else 0

def atIndex (v : Nat) (n : Node cfg) : Nat :=
  if ∃ i : Road cfg, n = Sum.inl i ∧ i.val = v then 1 else 0

def roadTotal : Nat := ∑ n : Node cfg, roadFlag n

def lifted (n m : Node cfg) : Nat :=
  ∑ i : Road cfg, ∑ j : Road cfg,
    if n = Sum.inl i ∧ m = Sum.inl j then
      natFlag (roadChoice i j)
    else 0

def emptyDelay (n : Node cfg) : ℝ :=
  ∑ c : Customer cfg, if n = Sum.inr c then (0 : ℝ) else 0

theorem roadFlag_one (n : Node cfg) : roadFlag n = 1 := by
  cases n with
  | inl i =>
    unfold roadFlag
    exact if_pos ⟨i, rfl⟩
  | inr c => exact Fin.elim0 c

theorem noNonroad (n : Node cfg) (h : roadFlag n = 0) : False :=
  Nat.zero_ne_one (h.symm.trans (roadFlag_one n))

theorem roadTotal_pos : 1 ≤ roadTotal := by
  have he :
      roadFlag startNode +
        (∑ n in Finset.univ.erase startNode, roadFlag n) = roadTotal := by
    unfold roadTotal
    exact Finset.add_sum_erase _ _ (Finset.mem_univ startNode)
  rw [← he, roadFlag_one]
  exact Nat.le_add_right _ _

theorem index_one (i : Road cfg) (n : Node cfg) :
    atIndex i.val n = 1 ↔ n = Sum.inl i := by
  constructor
  · intro h
    unfold atIndex at h
    by_cases hx : ∃ j : Road cfg, n = Sum.inl j ∧ j.val = i.val
    · obtain ⟨j, hn, hj⟩ := hx
      have hji : j = i := Fin.ext hj
      rw [hji] at hn
      exact hn
    · rw [if_neg hx] at h
      exact (Nat.zero_ne_one h).elim
  · intro hn
    unfold atIndex
    exact if_pos ⟨i, hn, rfl⟩

theorem lifted_eq (n m : Node cfg) :
    lifted n m = if n = startNode ∧ m = endNode then 1 else 0 := by
  unfold lifted
  rw [Finset.sum_eq_single (depot cfg)]
  · rw [Finset.sum_eq_single (terminal cfg)]
    · simp [roadChoice, natFlag, startNode, endNode]
    · intro j _ hj
      simp [roadChoice, natFlag, hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    simp [roadChoice, natFlag, hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem lifted_one (n m : Node cfg) (h : lifted n m = 1) :
    n = startNode ∧ m = endNode := by
  rw [lifted_eq] at h
  by_cases he : n = startNode ∧ m = endNode
  · exact he
  · rw [if_neg he] at h
    exact (Nat.zero_ne_one h).elim

theorem rowSum (n : Node cfg) :
    (∑ m : Node cfg, lifted n m) = lifted n endNode := by
  refine Finset.sum_eq_single endNode ?_ ?_
  · intro m _ hm
    simp [lifted_eq, hm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem colSum (n : Node cfg) :
    (∑ m : Node cfg, lifted m n) = lifted startNode n := by
  refine Finset.sum_eq_single startNode ?_ ?_
  · intro m _ hm
    simp [lifted_eq, hm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem exFeasible : (submitted cfg).feasible exInput exPlan := by
  refine ⟨?_, fun _ _ u => Fin.elim0 u, ?_, ?_, ?_, ?_,
    fun _ u => Fin.elim0 u, ?_, fun _ _ u => Fin.elim0 u,
    fun _ _ u => Fin.elim0 u, ?_⟩
  · intro n m k
    change lifted n m = 0 ∨ lifted n m = 1
    rw [lifted_eq]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro k
    change natFlag false = 0 ∨ natFlag false = 1
    simp [natFlag]
  · intro n k
    change (0 : ℝ) ≥ 0
    exact le_rfl
  · intro n k
    change emptyDelay n ≥ 0 ∧ emptyDelay n ≥ 0 ∧
      (roadFlag n = 1 → emptyDelay n = 0 ∧ emptyDelay n = 0)
    simp [emptyDelay]
  · intro n k
    change rankVal n ≤ roadTotal ∧ (roadFlag n = 0 → rankVal n = 0)
    constructor
    · unfold rankVal
      split
      · exact roadTotal_pos
      · exact Nat.zero_le _
    · intro h
      exact (noNonroad n h).elim
  · intro n m k
    change lifted n m ≤ lifted n m
    exact le_rfl
  refine ⟨?_, ?_, ?_, fun _ u => Fin.elim0 u,
    fun _ u => Fin.elim0 u, fun _ u => Fin.elim0 u,
    fun n h => (noNonroad n h).elim,
    fun n h => (noNonroad n h).elim,
    fun _ u => Fin.elim0 u, fun _ u => Fin.elim0 u, ?_⟩
  · intro n k h
    have hn : n = startNode := (index_one (depot cfg) n).mp h
    change (∑ m : Node cfg, lifted n m) = 1
    rw [rowSum, hn]
    simp [lifted_eq]
  · intro n k h
    have hn : n = endNode := (index_one (terminal cfg) n).mp h
    change (∑ m : Node cfg, lifted m n) = 1
    rw [colSum, hn]
    simp [lifted_eq]
  · intro n k h
    change roadFlag n = 1 ∧ atIndex (depot cfg).val n = 0 ∧
      atIndex (terminal cfg).val n = 0 at h
    have hs : n ≠ startNode := by
      intro he
      exact Nat.zero_ne_one
        (h.2.1.symm.trans ((index_one (depot cfg) n).mpr he))
    have ht : n ≠ endNode := by
      intro he
      exact Nat.zero_ne_one
        (h.2.2.symm.trans ((index_one (terminal cfg) n).mpr he))
    change (∑ m : Node cfg, lifted m n) ≤ 1 ∧
      (∑ m : Node cfg, lifted m n) = (∑ m : Node cfg, lifted n m)
    rw [colSum, rowSum]
    simp [lifted_eq, hs, ht]
  refine ⟨?_, ?_, fun _ _ u => Fin.elim0 u,
    fun _ _ u => Fin.elim0 u, fun _ _ _ u => Fin.elim0 u,
    fun _ _ u => Fin.elim0 u, fun _ u => Fin.elim0 u,
    fun _ u => Fin.elim0 u, ?_, ?_⟩
  · intro n k h
    rfl
  · intro n m k h
    change (0 : ℝ) ≥
      0 + (∑ i : Road cfg, ∑ j : Road cfg,
        if n = Sum.inl i ∧ m = Sum.inl j then (0 : ℝ) else 0) -
      0 * (1 - (lifted n m : ℝ))
    simp
  · intro k
    refine le_trans (le_of_eq ?_) (zero_le_one : (0 : ℝ) ≤ 1)
    apply Finset.sum_eq_zero
    intro u _
    exact Fin.elim0 u
  refine ⟨?_, fun _ u => Fin.elim0 u, ?_,
    fun _ _ u => Fin.elim0 u,
    fun n _ h => (noNonroad n h).elim⟩
  · intro n m k h
    have hn : n = startNode := (index_one (depot cfg) n).mp h.1
    have hm : m = endNode := (index_one (terminal cfg) m).mp h.2
    change lifted n m = 1 - natFlag false
    rw [hn, hm]
    simp [lifted_eq, natFlag]
  · intro n m k h
    have he := lifted_one n m h
    change (rankVal n : Int) - (rankVal m : Int) ≤
      (roadTotal : Int) * (1 - (lifted n m : Int)) - 1
    rw [he.1, he.2]
    simp [rankVal, nodes_ne, lifted_eq]

-- The legal input has capacity -1, so every reference route violates the empty-load bound.
theorem noRoute (r : Route cfg) (h : routeOk exInput r) : False := by
  have ha := h.2.2.2.2.2
  have hb := ha.2.2.2.2.2
  have hc : (∑ c : Customer cfg, ∑ u : Drone cfg,
      exInput.demand c * served r u c) ≤ (-1 : ℝ) :=
    hb.2.2.2.2.2.1
  have hz : (∑ c : Customer cfg, ∑ u : Drone cfg,
      exInput.demand c * served r u c) = (0 : ℝ) := by
    apply Finset.sum_eq_zero
    intro c _
    exact Fin.elim0 c
  rw [hz] at hc
  exact (not_le_of_gt (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1))) hc

end
end P0189Example

open P0189Example

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a := WholeReference.model cfg) (b := submitted cfg)
    exInput exPlan exLegal exFeasible ?_ (hall cfg)
  rintro ⟨x, hx, _, _⟩
  exact noRoute _ (hx.1 (0 : WholeReference.Group cfg))

#print axioms verified
