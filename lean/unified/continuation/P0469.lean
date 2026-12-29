import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace UnreachablePurchase
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open scoped Classical
/- Zero utility rules out a purchase at the first observation. The reference
   checks an adversary law only after positive-probability transitions.
   The submission also checks syntactically compatible null histories. -/
abbrev p : Parameter := ⟨1,2,1⟩
def offer : Offer p := ⟨{0},by simp [p]⟩
def typicalOnly : Hidden p := ⟨false,fun _ i => if i.isSome then 0 else 1⟩
def nullLaw : Hidden p := ⟨true,fun _ _ => 0⟩
def d : Input p where
  revenue := fun _ => 1
  utility := fun _ => 0
  contamination := 0
  knownBound := 0
  adversary := fun history => match history with
    | [] => typicalOnly
    | a :: _ => if a.observed.2.isSome then nullLaw else typicalOnly
def x : Plan p := fun _ s => if s = offer then 1 else 0

theorem proper : lawOK typicalOnly.law := by
  intro s
  refine ⟨?_,?_⟩
  · simp [Choice,Fintype.sum_option,typicalOnly]
  · intro i
    cases i <;> simp [typicalOnly,compatible]
theorem legal : (model p).accepts d := by
  refine ⟨by decide,by decide,le_rfl,zero_lt_one,le_rfl,fun _ =>
    ⟨zero_le_one,le_rfl,le_rfl,zero_le_one⟩,proper,?_⟩
  intro s i _ hi
  cases i with
  | some j =>
    change 0 < typical d s (some j) at hi
    simp [typical,d] at hi
  | none =>
    refine ⟨proper,?_⟩
    intro u c _ _
    change ((0:ℕ):ℝ) ≤ d.contamination * p.horizon
    simp [d]
theorem good : (model p).feasible d x := by
  intro l _ _
  refine ⟨?_,?_⟩
  · simp [x]
  · intro i
    unfold x
    split <;> simp

theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y) : False := by
  have law := h.2.2.1 [(offer,some 0)] (by
    refine ⟨by decide,?_⟩
    intro o ho
    have he := List.mem_singleton.mp ho
    subst o
    exact Or.inr ⟨0,by simp [offer],rfl⟩) offer
  have z := law.2
  simp [d,nullLaw] at z
end
end UnreachablePurchase
open UnreachablePurchase
theorem verified : ¬ (∀ q : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  obtain ⟨y,hy,_,_⟩ := ((h p).2 d legal ((WholeReference.model p).observe d x)
    ((WholeReference.model p).value d x)).mp ⟨x,good,rfl,rfl⟩
  exact bad y hy
#print axioms verified
