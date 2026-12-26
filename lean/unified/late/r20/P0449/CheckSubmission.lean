import PlanGraph
import Submission
open Lean in
macro "refmoves" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "moves"
open Lean in
macro "refimmediate" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "immediate"
open Lean in
macro "refcoefficient" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "coefficient"
open Lean in
macro "refscore" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "score"
open Lean in
macro "refbest" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "best"
open Lean in
macro "refbaseData" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "baseData"
open Lean in
macro "refconsistency" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "consistency"
open Lean in
macro "refrealizedCost" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "realizedCost"
open FleetContinuationScopes
open scoped BigOperators

namespace R20Fleet
noncomputable section
open Classical
variable {p : Parameter}

theorem moveEq (d : Input p) (s : State p) (v : Demand p) (x : Decision p) :
    refmoves d s v x ↔ candidatePhysical s v x := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a, fun j => (b j).1.symm, c, fun j => (b j).2⟩
  · rintro ⟨a,b,c,e⟩
    exact ⟨a, fun j => ⟨(b j).symm,e j⟩,c⟩

theorem scoreEq (d : Input p) (t : Nat) (x : Decision p) :
    refscore .supplied d t x = candidateScore d t x := by
  have forbid : (∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l)) ↔
      (∃ l, d.allowed l = false ∧ ∃ i j, x.send i j (some l) ≠ 0) := by
    constructor
    · rintro ⟨i,j,l,h,u⟩
      exact ⟨l,h,i,j,u.ne'⟩
    · rintro ⟨l,h,i,j,u⟩
      exact ⟨i,j,l,h,Nat.pos_of_ne_zero u⟩
  by_cases bad : ∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l)
  · rw [positiveIncompatibleDispatchCostsInfinity _ _ _ _ bad, candidateScore, if_pos (forbid.mp bad)]
  · rw [candidateScore, if_neg (mt forbid.mpr bad)]
    change (if ∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l) then (⊤ : WithTop ℝ)
      else ↑((∑ i, ∑ j, ∑ l, d.cost t i j l * (x.send i j l : ℝ)) +
        ∑ j, ∑ q, if x.segment j q then d.slope (t+1) j q else 0)) = _
    rw [if_neg bad]
    simp only [mul_ite, mul_one, mul_zero]

theorem bestEq (d : Input p) (t : Nat) (s : State p) (v : Demand p) (x : Decision p) :
    refbest .supplied d t s v x ↔ bestDispatch d t s v x := by
  change (refmoves d s v x ∧ ∀ y, refmoves d s v y →
    refscore .supplied d t x ≤ refscore .supplied d t y) ↔ _
  simp only [moveEq,scoreEq,bestDispatch]

theorem pathEq (d : Input p) (a : Rule p) (n t : Nat) (s : State p) :
    refconsistency .supplied d a n t s ↔ follows d a n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    change (∀ v, 0 < d.mass t s v → refbest .supplied d t s v (a.act t s v) ∧
      refconsistency .supplied d a n (t+1) (a.act t s v).nextState) ↔ _
    rw [follows]
    simp only [bestEq, ih]

theorem costEq (d : Input p) (a : Rule p) (n t : Nat) (s : State p) :
    refrealizedCost d a n t s = costToGo d a n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    change (∑' v : Demand p, d.mass t s v * (refimmediate d t (a.act t s v) +
       refrealizedCost d a n (t+1) (a.act t s v).nextState)) = _
    rw [costToGo]
    apply tsum_congr
    intro v
    rw [ih]
    rfl

-- A forbidden load is physically possible, yet can never be optimal.
-- Relabel every sent load as empty without changing arrivals or segment choices.
def relocate (x : Decision p) : Decision p :=
  {x with send := fun i j l => if l = none then ∑ m, x.send i j m else 0}

theorem relocateEq (x : Decision p) (i j : I p) :
    (∑ l, (relocate x).send i j l) = ∑ m, x.send i j m := by
  simp [relocate]

theorem relocatePhysical (s : State p) (v : Demand p) (x : Decision p)
    (h : candidatePhysical s v x) : candidatePhysical s v (relocate x) := by
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · intro i
    simp only [relocateEq]
    exact h.1 i
  · intro j
    simp only [relocateEq]
    exact h.2.1 j
  · intro i j l
    simp [relocate]

theorem finiteBest (d : Input p) (t : Nat) (s : State p) (v : Demand p)
    (x : Decision p) (h : bestDispatch d t s v x) :
    candidateScore d t x < ⊤ := by
  apply lt_of_le_of_lt (h.2 _ (relocatePhysical s v x h.1))
  rw [← scoreEq]
  apply noIncompatibleDispatchHasFiniteCost
  simp [relocate]

theorem incompatibleUnused (d : Input p) (t : Nat) (s : State p) (v : Demand p)
    (x : Decision p) (h : bestDispatch d t s v x) (l : L p) (bad : d.allowed l = false)
    (i j : I p) : x.send i j (some l) = 0 := by
  by_contra hn
  have lt := finiteBest d t s v x h
  rw [← scoreEq, positiveIncompatibleDispatchCostsInfinity _ _ _ _ ⟨i,j,l,bad,Nat.pos_of_ne_zero hn⟩] at lt
  exact lt_irrefl _ lt
#print axioms incompatibleUnused

theorem result (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    cases d with
    | inl z => exact ⟨x,(moveEq z.data z.state z.demand x).mp h,rfl,(scoreEq z.data z.period x).symm⟩
    | inr z => exact ⟨x,(pathEq z x p.periods 0 z.initial).mp h,rfl,
        congrArg (fun y : ℝ => (y : WithTop ℝ)) (costEq z x p.periods 0 z.initial).symm⟩
  · intro d _ x h
    cases d with
    | inl z => exact ⟨x,(moveEq z.data z.state z.demand x).mpr h,rfl,scoreEq z.data z.period x⟩
    | inr z => exact ⟨x,(pathEq z x p.periods 0 z.initial).mpr h,rfl,
        congrArg (fun y : ℝ => (y : WithTop ℝ)) (costEq z x p.periods 0 z.initial)⟩
end
end R20Fleet
#check R20Fleet.result
#print axioms R20Fleet.result
