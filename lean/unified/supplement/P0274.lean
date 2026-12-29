import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
namespace BusSignRecovery
open WholeReference ModelJudge
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

private theorem atUnique {n : ℕ} (a : Fin n → Bool)
    (h : (∑ i, if a i = true then (1:ℝ) else 0) = 1) (f : Fin n → ℝ) :
    ((∑ i, if a i = true then f i else 0) = 1) ↔ ∀ i, a i = true → f i = 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have card : (Finset.univ.filter (fun i => a i = true)).card = 1 := Nat.cast_eq_one.mp h
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp card
  have hj' (i) : a i = true ↔ i = j := by
    have m := (Finset.mem_filter (s := Finset.univ) (p := fun k => a k = true) (a := i))
    simpa [hj] using m.symm
  rw [← Finset.sum_filter, hj, Finset.sum_singleton]
  simp [hj']

theorem sameFeasible (p : Parameter) (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  have h₁ := atUnique d.sourceNode hd.1.1
  have h₂ := atUnique d.sinkNode hd.1.2.1
  simp only [model, startFlow, endFlow, internalFlow, submitted, Bool.not_eq_true, h₁, h₂]
  constructor
  · rintro ⟨s,t,f,q,e,m,c,b⟩
    refine ⟨s,t,f,?_,b,e,q,m,c⟩
    intro k i j h
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun g => h ⟨a,g⟩)
  · rintro ⟨s,t,f,_,b,e,q,m,c⟩
    exact ⟨s,t,f,q,e,m,c,b⟩

theorem sameScore (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = -((submitted p).value d x : ℝ) := by
  simp only [model, negativeCost, submitted, zero_sub, neg_mul, Finset.sum_neg_distrib]

def recover (p : Parameter) : Model (Input p) (Plan p) ℝ :=
  { submitted p with
    sense := match (submitted p).sense with | .min => .max | .max => .min
    value := fun d x => -((submitted p).value d x : ℝ) }

theorem sameGraph (p : Parameter) : PlanGraph.Equivalent (model p) (recover p) := by
  refine ⟨rfl, ?_⟩
  intro d hd plan value
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(sameFeasible p d hd x).mp hx,hp,(sameScore p d x).symm.trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(sameFeasible p d hd x).mpr hx,hp,(sameScore p d x).trans hv⟩

theorem sameRanking (p : Parameter) (d : Input p) (x y : Plan p) :
    (model p).sense = .max ∧ (submitted p).sense = .min ∧
    (((model p).value d x : ℝ) ≥ (model p).value d y ↔
     ((submitted p).value d x : ℝ) ≤ (submitted p).value d y) := by
  refine ⟨rfl,rfl,?_⟩
  rw [sameScore, sameScore]
  exact neg_le_neg_iff

theorem strictMismatch (p : Parameter) : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  intro h
  exact (by decide : Sense.max ≠ Sense.min) h.1
end
end BusSignRecovery
#print axioms BusSignRecovery.sameGraph
#print axioms BusSignRecovery.sameRanking
#print axioms BusSignRecovery.strictMismatch
