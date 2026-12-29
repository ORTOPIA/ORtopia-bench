import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 12000000
set_option maxRecDepth 4500
set_option linter.unusedVariables false
set_option autoImplicit false
open WholeReference
noncomputable section
open Classical

-- Both demands are zero. At zero prices and costs, the reference true branch
-- permits the zero menu, but the submission requires a strict profit advantage.
private def cdf471 (t : ℝ) := if 0 ≤ t then (1:ℝ) else 0
private def market471 : Market := ⟨0,0,0,1,fun _ => cdf471⟩
private def offer471 : Contract := ⟨0,0,0⟩

private theorem valid471 : distribution cdf471 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    by_cases ht : 0 ≤ t
    · simp [cdf471,ht,not_lt.mpr ht]
    · simp [cdf471,ht]
  · intro t u hu
    by_cases ht : 0 ≤ t
    · simp [cdf471,ht,ht.trans hu]
    · unfold cdf471
      rw [if_neg ht]
      split <;> simp
  · intro t e he
    by_cases ht : 0 ≤ t
    · refine ⟨1,zero_lt_one,?_⟩
      intro y h _
      simp [cdf471,ht,ht.trans h,he]
    · refine ⟨-t,neg_pos.mpr (lt_of_not_ge ht),?_⟩
      intro y _ hy
      have hn : ¬ 0 ≤ y := by linarith
      simp [cdf471,ht,hn,he]
  · intro e he
    refine ⟨0,?_⟩
    simp [cdf471,he]

private theorem permitted471 : (model true).accepts market471 :=
  ⟨zero_le_one, le_rfl,fun _ => valid471,fun _ _ => le_rfl⟩

private theorem feasible471 : (model true).feasible market471 (offer471,offer471) := by
  change feasible market471 true (offer471,offer471)
  simp [feasible,market471,domain,retailer,mixture,offer471]

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model true) (b := submitted true)
    market471 (offer471,offer471) permitted471 feasible471 ?_ (hall true)
  rintro ⟨x,hx,_,_⟩
  have hs := (hx.2.2.2.2.2 rfl).2
  rcases hs with empty | ⟨mf,mn,hf,hn,hlt⟩
  · apply empty
    refine ⟨0,offer471,?_⟩
    simp [offer471,market471]
  · have hnonneg := hn.2 0 (by
      refine ⟨offer471,?_⟩
      simp [offer471,market471])
    obtain ⟨y,hy,hval⟩ := hf.1
    have hhi := hy.2.2.2.1
    simp [market471] at hhi hval
    linarith

end

#print axioms verified
