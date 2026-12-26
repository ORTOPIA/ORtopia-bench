import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Data.Fintype.BigOperators
namespace Trips
open WasteTwoDay
open scoped BigOperators
variable {p : GParam}
abbrev Bin (p : GParam) := Fin p.points
abbrev Sign (p : GParam) := Bin p → Bool
structure Manifest (p : GParam) where
  plan : Plan p
  space : Bool → Bin p → ℝ
  quantity : Bool → Bin p → ℝ
  carried : Bool → Nat → ℝ

def partialLoad (x : Plan p) (q : Bool → Bin p → ℝ) (t : Bool) (n : Nat) :=
  ∑ j : Bin p, if j.val < n then q t (x.order t j) else 0
def check (d : GInput p) (m : Manifest p) := ∀ t,
  let x := m.plan
  (∀ i, m.space t i = (if t then target d x false i - d.low i else d.initial i) ∧
    0 ≤ m.space t i ∧ m.quantity t i = target d x t i-m.space t i ∧
    0 ≤ m.quantity t i ∧ m.quantity t i ≤ (if t then 1 else 2) * d.capacity i ∧
    (if t then d.secondMean i else d.low i) ≤ target d x t i) ∧
  (∀ n, m.carried t n = partialLoad x m.quantity t n ∧ 0 ≤ m.carried t n ∧
    m.carried t n ≤ d.truckCapacity) ∧
  (0 ≤ duration x t ∧ duration x t ≤ d.durationLimit t) ∧
  (∀ v, 0 ≤ x.start t v ∧ x.start t v ≤ d.latest v ∧ (v ∉ route x t → x.start t v = 0)) ∧
  (∀ e ∈ arcs x t, x.start t e.1 + d.service e.1 + d.travel t e.1 e.2 ≤ x.start t e.2)
def record (d : GInput p) (x : Plan p) : Manifest p where
  plan := x
  space := fun t i => if t then target d x false i - d.low i else d.initial i
  quantity := pickup d x
  carried := partialLoad x (pickup d x)

theorem quantity (d : GInput p) (x : Plan p) (t : Bool) (i : Bin p) :
    0 ≤ (record d x).space t i ∧ 0 ≤ pickup d x t i ∧
    pickup d x t i ≤ (if t then 1 else 2) * d.capacity i ∧
    (if t then d.secondMean i else d.low i) ≤ target d x t i := by
  obtain ⟨a,b,c,e,f,g,h⟩ := d.levelBounds i
  cases t <;> cases h₁ : x.high false i <;> cases h₂ : x.high true i <;>
    norm_num [pickup,record,target,h₁,h₂] <;> (repeat' constructor) <;> linarith
theorem loaded (d : GInput p) (x : Plan p) (t : Bool) (n : Nat) :
    0 ≤ partialLoad x (pickup d x) t n ∧ partialLoad x (pickup d x) t n ≤ load d x t := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split
    · exact (quantity d x t _).2.1
    · exact le_rfl
  · unfold load partialLoad
    rw [← (x.order t).sum_comp (pickup d x t)]
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact (quantity d x t _).2.1
theorem unloadFull (d : GInput p) (x : Plan p) (t : Bool) :
    partialLoad x (pickup d x) t p.points = load d x t := by
  unfold load partialLoad
  simp only [Fin.isLt,if_true]
  exact (x.order t).sum_comp (pickup d x t)
theorem service (d : GInput p) (v : Node p) : 0 ≤ d.service v := by
  rcases v with t|i|j
  · exact (d.serviceBounds.1 t).ge
  · exact (d.serviceBounds.2.1 _).le
  · exact (d.serviceBounds.2.2 _).le
theorem timeOrder (d : GInput p) (x : Plan p) (t : Bool) (a z : Node p) (L : List (Node p))
    (h : ∀ e ∈ (a::L++[z]).zip (L++[z]),
      x.start t e.1 + d.service e.1 + d.travel t e.1 e.2 ≤ x.start t e.2) :
    x.start t a ≤ x.start t z := by
  have leg : ∀ u v, x.start t u + d.service u + d.travel t u v ≤ x.start t v →
      x.start t u ≤ x.start t v := by
    intro u v h
    by_cases e : u=v
    · rw [e]
    · linarith [(d.arcBounds u v e).2 t,service d u]
  induction L generalizing a with
  | nil => exact leg _ _ (h (a,z) (by simp))
  | cons u L ih =>
    apply (leg a u (h (a,u) (by simp))).trans
    apply ih
    intro e he
    exact h _ (List.mem_cons_of_mem _ he)

theorem encode (d : GInput p) (x : Plan p) (h : feasible d x) :
    check d (record d x) := by
  intro t
  obtain ⟨cap,limit,win,travel⟩ := h t
  have hours : 0 ≤ duration x t := by
    apply sub_nonneg.mpr
    apply timeOrder d x t (depot t) (depot (!t))
      (List.ofFn (fun i => point (x.order t i)) ++ [unload (x.disposal t)])
    simpa [arcs,route] using travel
  refine ⟨?_,?_,⟨hours,limit⟩,win,travel⟩
  · intro i
    have b := quantity d x t i
    exact ⟨rfl,b.1,rfl,b.2⟩
  · intro n
    have b := loaded d x t n
    exact ⟨rfl,b.1,b.2.trans cap⟩
theorem amount {d : GInput p} {m : Manifest p} (h : check d m) :
    m.quantity = pickup d m.plan := by
  funext t i
  rw [((h t).1 i).2.2.1,((h t).1 i).1]
  rfl
theorem decode {d : GInput p} {m : Manifest p} (h : check d m) : feasible d m.plan := by
  intro t
  obtain ⟨_,loads,hours,win,travel⟩ := h t
  have cap := (loads p.points).2.2
  rw [(loads p.points).1,amount h,unloadFull] at cap
  exact ⟨cap,hours.2,win,travel⟩
def overflowTerm (d : GInput p) (x : Plan p) (t : Bool) (i : Bin p) :=
  let mean := if t then d.secondMean i else d.low i
  d.overflow i * ((if mean+2 ≥ target d x t i then 1 else 0) +
    (if mean-2 ≥ target d x t i then 1 else 0))/2
theorem spill (d : GInput p) (x : Plan p) :
    (∑ t : Bool,∑ i, overflowTerm d x t i) = overflow d x := by
  rw [Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,b,c,e,f,g,h⟩ := d.levelBounds i
  cases h₁ : x.high false i <;> cases h₂ : x.high true i <;>
    simp only [target,overflowTerm,h₁,h₂,if_true,Bool.false_eq_true,if_false] <;>
    (repeat' split) <;> first | linarith | ring
def failure (d : GInput p) (m : Manifest p) (t : Bool) :=
  let excess := fun a : Sign p => ∑ i, (m.quantity t i + if t then
    (if a i then (2:ℝ) else -2) else 0)
  (∑ a : Sign p, if excess a > d.truckCapacity then (1:ℝ) else 0) /
    (∑ _ : Sign p, (1:ℝ))
theorem regular {d : GInput p} {m : Manifest p} (h : check d m) :
    failure d m false = 0 := by
  have okay := (decode h false).1
  simp [failure,amount h,show ¬ d.truckCapacity < ∑ i,pickup d m.plan false i from not_lt.mpr okay,gt_iff_lt]
theorem uncertain {d : GInput p} {m : Manifest p} (h : check d m) :
    failure d m true = failureProbability d m.plan := by
  simp only [failure,amount h,if_true,Finset.sum_add_distrib,failureProbability,load,gt_iff_lt]
  simp [Sign,Bin,Fintype.card_fun]
def expense (d : GInput p) (m : Manifest p) :=
  routing d m.plan + (∑ t : Bool, ∑ i, overflowTerm d m.plan t i) +
  ∑ t : Bool, d.psi*(∑ i,d.detour t i)/(p.points:ℝ)*failure d m t

theorem objective {d : GInput p} {m : Manifest p} (h : check d m) :
    expense d m = (gold p).value d m.plan := by
  change expense d m = routing d m.plan + overflow d m.plan + routeFailure d m.plan
  unfold expense routeFailure
  rw [spill,Fintype.sum_bool,regular h,uncertain h]
  ring

def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Manifest p
  accepts := fun _ => True
  feasible := check
  observe := fun _ m => m.plan
  value := expense
  sense := .min
end Trips
open Trips WasteTwoDay
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨record d x,encode d x h,rfl,objective (encode d x h)⟩
  · exact fun d _ x h => ⟨x.plan,decode h,rfl,(objective h).symm⟩
end
#print axioms Trips.quantity
#print axioms Trips.loaded
#print axioms Trips.timeOrder
#print axioms Trips.encode
#print axioms Trips.decode
#print axioms Trips.spill
#print axioms Trips.regular
#print axioms Trips.uncertain
#print axioms effective

#check Trips.quantity
#check Trips.loaded
#check Trips.timeOrder
#check Trips.encode
#check Trips.decode
#check Trips.spill
#check Trips.regular
#check Trips.uncertain
#check effective
