import History
import Projection
import Mathlib.Tactic.FinCases

open WholeReference History522 Pricing522 TwoCurvePricing
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

/-- A reference point unattainable by any choice of auxiliary information.
    This uses only the public quote's P_info, not a lack of feasible trees. -/
theorem missingPublicPoint :
    ∃ x : Plan par, (model par).accepts data ∧
      PlanGraph.Reachable (model par) data x (1/2) ∧
      ∀ m : Main par, keepsInfo m → ∀ v, ¬ PlanGraph.Reachable m data x v := by
  obtain ⟨A,hA⟩ := History522.hidden
  refine ⟨quote A,admissible,⟨quote A,accepted A,rfl,cost A⟩,?_⟩
  rintro m hm v ⟨y,hy,he,_⟩
  have hi := hm data y hy
  rw [he] at hi
  exact hA (infoNeeded hi)

/-- The finite tree and its exact regret are kept as independent outputs. -/
theorem missingJoint :
    ∃ x : Plan par, (model par).accepts data ∧
      PlanGraph.Reachable (model par) data x (1/2) ∧
      ∀ (i : Instance) (t : Tree) (v r : ℝ), ¬ joint data i x t v r := by
  obtain ⟨x,hd,hx,hn⟩ := missingPublicPoint
  refine ⟨x,hd,hx,?_⟩
  intro i t v r hj
  exact hn (submitted par) (mainKeeps par) v ((jointIff _ _ _ _ _ _).mp hj).1

theorem anyExtension (m : Main par) (hm : keepsInfo m) :
    ¬ PlanGraph.Equivalent (model par) m := by
  obtain ⟨x,hd,hx,hn⟩ := missingPublicPoint
  intro h
  exact hn m hm _ ((h.2 data hd x (1/2)).mp hx)

theorem verified :
    ¬ (∀ p : WholeReference.Parameter,
      PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  exact anyExtension (submitted par) (mainKeeps par) (h par)

theorem completeVerified (side : (p : Parameter) → Input p → Instance) :
    ¬ (∀ p : WholeReference.Parameter,
      PlanGraph.Equivalent (WholeReference.model p) (projection p (side p))) := by
  intro h
  exact anyExtension _ (projectionKeeps (side par)) (h par)

theorem allTreeEncodings (m : (p : Parameter) → Main p)
    (hm : ∀ p, keepsInfo (m p)) :
    ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (m p)) := by
  intro h
  exact anyExtension _ (hm par) (h par)

/-- Explicit side data: x=T=2, M=1, one interval, two ordinary prices and
    two different linear curves. There really is a feasible side tree. -/
def exampleSide : Instance where
  inventory := 2
  horizon := 2
  cap := 1
  lengths := [2]
  ordinary := fun a => if a then 2 else 1
  shutoff := some 2
  A := fun i => if i then 1 else 2
  B := fun i => if i then 1/2 else 1
  benchmark := fun i => if i then 1 else 2

theorem batchSize : batch exampleSide 2 = 3 := by
  have hb : ⌊(2:ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  norm_num [batch,exampleSide,hb]

theorem sideAllowed : allowed exampleSide := by
  refine ⟨by norm_num [exampleSide],by norm_num [exampleSide],by norm_num [exampleSide],
    by norm_num [exampleSide],by norm_num [exampleSide],by norm_num [exampleSide],
    by norm_num [exampleSide],?_,?_⟩
  · intro a
    cases a <;> norm_num [exampleSide]
  · intro c
    refine ⟨by cases c <;> norm_num [exampleSide],by cases c <;> norm_num [exampleSide],?_⟩
    intro dt hdt a
    have he : dt = 2 := by simpa [exampleSide] using hdt
    subst dt
    unfold probability
    rw [batchSize]
    cases a <;> cases c <;> norm_num [exampleSide,demand]

theorem linkedSide : links data exampleSide := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro c dt hdt q hq
  have he : dt = 2 := by simpa [exampleSide] using hdt
  subst dt
  unfold rateProb
  rw [batchSize]
  change (1:ℝ) ≤ q ∧ q ≤ 2 at hq
  cases c <;> norm_num [exampleSide,demand] <;>
    rw [max_eq_right (by linarith [hq.2])] <;> constructor <;> linarith [hq.1,hq.2]

theorem concreteJointFailure :
    allowed exampleSide ∧ links data exampleSide ∧
    PlanGraph.Reachable Pricing522.finite exampleSide (off exampleSide.lengths) 1 ∧
    ¬ PlanGraph.Equivalent (model par) (projection par (fun _ => exampleSide)) :=
  ⟨sideAllowed,linkedSide,
    ⟨off exampleSide.lengths,off_valid _ _ _ sideAllowed.1,rfl,off_value _⟩,
    anyExtension _ (projectionKeeps _)⟩

/-- Scope guard. In the full source input, the probability of zero arrivals
    on (0,2] would equal exp(-2), which is positive. The abstract reference
    permits this one-jump input but the stronger stochastic law does not. -/
theorem violatesSourcePoisson : ¬ sourceInput par data := by
  intro h
  have hp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 1 (fun j => (2:ℝ) * j) (fun _ => 0)
    ⟨by norm_num,by intro j; fin_cases j; norm_num⟩
  norm_num [data,count,sample,Fin.forall_fin_one] at hp
  exact (Real.exp_pos (-2)).ne' hp.symm

#print axioms missingPublicPoint
#print axioms missingJoint
#print axioms anyExtension
#print axioms verified
#print axioms completeVerified
#print axioms allTreeEncodings
#print axioms sideAllowed
#print axioms linkedSide
#print axioms concreteJointFailure
#print axioms violatesSourcePoisson
end
