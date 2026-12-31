import Submission
import PlanGraph
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/- A one-point design space, zero calls, no initial observation, and the
degenerate Gaussian process with constant mean 1 and zero covariance.
All recommendations coincide. Under the submitted objective P even
pathwise regret is zero, whereas the required realised value is one. -/
namespace SingletonRegret
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

private def p : Parameter := ⟨1,0⟩
private abbrev Point := Fin p.nDim → ℝ
private def center : Point := fun _ => 0
private def psd (domain : Point → Prop) (k : Point → Point → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Point) (_ : ∀ i, domain (x i)) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * k (x i) (x j) * a j
private def d : Input p where
  inDomain := fun x => x = center
  response := fun _ => 1
  priorMean := fun _ => 1
  covariance := fun _ _ => 0
  observed := Fin.elim0
  measured := Fin.elim0
  budget := 0
  batchSize := 1
  project := fun _ => center
  positiveSemidefinite := psd

private def terminal : Plan p := ⟨center⟩
theorem referenceInput : (WholeReference.model p).accepts d := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨rfl, ?_⟩
    intro y hy
    change y = center at hy
    subst y
    exact le_rfl
  · change psd (fun x => x = center) (fun _ _ => 0)
    intro n x _ a
    simp
  · intro x y _
    rfl
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

-- The public checker erases participant-side input predicates. Establish
-- the entire restricted domain separately on this very same witness.
theorem candidateInput : (submitted p).accepts d ∧
    0 < p.nDim ∧ (p.nRecord = 0 ∧ d.budget = 0) ∧
    (∃ x, d.inDomain x) ∧
    ∀ u v, d.inDomain u ∧ d.inDomain v → u = v := by
  refine ⟨by trivial, by decide, ⟨rfl, rfl⟩, ⟨center, rfl⟩, ?_⟩
  intro u v h
  change u = center ∧ v = center at h
  exact h.1.trans h.2.symm

theorem actualLoss (x y : Point) (hx : d.inDomain x) (hy : d.inDomain y) :
    d.response x - d.response y = 0 := by
  change x = center at hx
  change y = center at hy
  have h : x = y := hx.trans hy.symm
  rw [h, sub_self]

theorem lossPair : PlanGraph.Reachable (submitted p) d terminal 0 := by
  refine ⟨terminal, rfl, rfl, ?_⟩
  change (1 : ℝ) - 1 = 0
  exact sub_self _

theorem missingResponse :
    ¬ PlanGraph.Reachable (submitted p) d terminal 1 := by
  rintro ⟨x, _, _, hv⟩
  change (1 : ℝ) - 1 = 1 at hv
  norm_num at hv

theorem separation : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  exact missingResponse (((h p).2 d referenceInput terminal 1).mp ⟨terminal, rfl, rfl, rfl⟩)

end
end SingletonRegret
#print axioms SingletonRegret.referenceInput
#print axioms SingletonRegret.candidateInput
#print axioms SingletonRegret.actualLoss
#print axioms SingletonRegret.lossPair
#print axioms SingletonRegret.missingResponse
#print axioms SingletonRegret.separation
