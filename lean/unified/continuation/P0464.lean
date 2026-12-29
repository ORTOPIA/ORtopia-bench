import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace TwoHits
open CompleteReliefEpigraph
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- Two sites joined by directed reverse roads. Both damage indicators may
   equal one in the raw public support. Each level alone has zero available
   capacity, so the submitted simultaneous response would need a nonnegative
   flow below -1. The reference dual is bounded on the same parameters.
   The GLM manuscript's extra nonnegative-capacity assumption excludes this
   witness. This is a strict public-domain result, not a common-domain claim. -/
abbrev p : Parameter := ⟨2,1,2,2⟩
def empty : Support := ⟨0,0,0⟩
def d : Input p where
  source := fun e => e
  target := fun e => if e = 0 then 1 else 0
  openCost := fun _ => 1
  space := fun _ => 1
  storing := fun _ => 1
  volume := fun _ => 1
  acquisition := fun _ => 0
  procurement := fun _ => 1
  holding := fun _ => 0
  shortage := fun _ => 0
  transport := fun _ _ => 0
  nominal := fun _ => 1
  lowerOrigin := fun _ => 0
  lowerDest := fun _ => 0
  demand := fun _ _ _ => empty
  supply := fun _ _ _ => empty
  usability := fun _ _ => empty
  occurrence := fun _ _ => 1/2
  available := fun _ _ => empty
def x : Plan p := ⟨fun _ => false,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
   fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,0⟩
theorem lower (e : E p) : roadLower d e = 0 := by
  change min (0:ℝ) (if (0:ℝ)<1 then (0-0-0)/1 else 0) = 0
  norm_num
theorem legal : (WholeReference.model p).accepts d := by
  change supportOK d
  refine ⟨?_,?_,fun e => ⟨zero_le_one,(lower e).symm,(lower e).symm⟩,?_,?_,?_,?_⟩ <;>
    norm_num [supported,d,empty]
theorem good : (WholeReference.model p).feasible d x := by
  refine ⟨fun _ _ => le_rfl,?_,?_⟩
  · intro i
    simp [d,x,bit]
  · intro v h
    have e₁ (e : E p) : v.origin e = 0 :=
      le_antisymm (h.2.2 e).1 ((h.2.2 e).2.2 (by decide)).1
    have e₂ (e : E p) : v.destination e = 0 :=
      le_antisymm (h.2.2 e).2.1 ((h.2.2 e).2.2 (by decide)).2
    change CompleteReliefEpigraph.inner d x v ≤ 0
    simp [CompleteReliefEpigraph.inner,x,d,empty,endpoint,e₁,e₂]
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  obtain ⟨policy,_,rows⟩ := h.2.2.1
  have test := rows ⟨⟨fun _ _ => 1,fun _ _ _ => 0,fun _ _ => 0,
    fun _ _ _ => 0,fun _ _ => 0⟩, by norm_num [d,empty]⟩
  have b := (test.2 0).2.1
  have nz := (test.2 0).1 0
  norm_num [d,p,Fin.sum_univ_two,Fin.sum_univ_one] at b nz
  linarith
end
end TwoHits

open TwoHits
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
