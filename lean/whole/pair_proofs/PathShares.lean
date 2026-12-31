import Submission
import PlanGraph
import Mathlib.Data.Real.Sqrt
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private euclidean aggDeviation aggNominal from WholeReference
open scoped BigOperators
namespace PathShares
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


theorem norm (f : J p → ℝ) : euclidean f = Real.sqrt (∑ j, (f j)^2) := by
  let a := ∑ j, (f j)^2
  have hn : 0 ≤ a := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h : ∃ v : ℝ, 0 ≤ v ∧ v*v = a :=
    ⟨Real.sqrt a,Real.sqrt_nonneg _,Real.mul_self_sqrt hn⟩
  have hs : 0 ≤ euclidean f ∧ euclidean f * euclidean f = a := Classical.epsilon_spec h
  exact (Real.sqrt_eq_iff_mul_self_eq hn hs.1).mpr hs.2 |>.symm

theorem cost (d : Input p) (x : Plan p) : (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model,aggNominal]
  rw [norm]
  simp only [H,K,R,D,J]
  ac_rfl

theorem constraints (d : Input p) (x : Plan p) (h : ∀ (_ : H p) (k : K p), 0 < p.paths k) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  constructor
  · rintro ⟨b,o,t,g,s,e1,e2,e3,e4,e5,e6⟩
    exact ⟨fun j => ⟨e1 j,e2 j,e3 j,e4 j,e5 j,e6 j⟩,o,t,g,fun m k => s m k (h m k),b⟩
  · rintro ⟨e,o,t,g,s,b⟩
    exact ⟨b,o,t,g,fun m k _ => s m k,fun j => (e j).1,fun j => (e j).2.1,
      fun j => (e j).2.2.1,fun j => (e j).2.2.2.1,fun j => (e j).2.2.2.2.1,
      fun j => (e j).2.2.2.2.2⟩

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ ∀ (_ : H p) (k : K p), 0 < p.paths k}
abbrev candGraph (p : Parameter) := submitted p
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(constraints d x ok.2).mpr hx,rfl,cost d x⟩
  · intro d ok x hx
    exact ⟨x,(constraints d x ok.2).mp hx,rfl,(cost d x).symm⟩
theorem pointwise (available : ∀ (_ : H p) (k : K p), 0 < p.paths k) :
    Equivalent (model p) (submitted p) := by
  exact ⟨rfl,fun d ok => (operational p).2 d ⟨ok,available⟩⟩

-- If any OD with a departure period has no path the reference has no feasible
-- plan at all. The counterexample has positive demand and one deviation direction.
theorem impossible (d : Input p) (m : H p) (k : K p) (h : p.paths k = 0) :
    ∀ x, ¬ (model p).feasible d x := by
  intro x hx
  have bad := hx.2.2.2.2.1 m k
  haveI : IsEmpty (R k) := ⟨fun i => (not_lt.mpr (Nat.zero_le _)) (h ▸ i.isLt : i.val < 0)⟩
  simp at bad

def testP : Parameter := ⟨1,1,1,fun _ => 0⟩
def testD : Input testP := ⟨fun _ => 1,fun _ => 2,fun _ => 0,fun _ => 2,fun _ => 0,
  fun _ _ => 1,fun _ _ => 1,fun _ _ _ _ => 0,1,2,fun _ _ _ => 0,fun _ _ _ => 1,1⟩
def testX : Plan testP := ⟨fun _ _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,fun _ _ => 0⟩
theorem submittedPlan : (submitted testP).feasible testD testX := by
  dsimp only [submitted,testD,testX,testP]
  norm_num
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model testP) (b := submitted testP) testD testX ?_
    submittedPlan ?_ (h testP)
  · exact zero_le_one
  · rintro ⟨y,hy,_⟩
    exact impossible testD ⟨0,by decide⟩ ⟨0,by decide⟩ rfl y hy
end
end PathShares
#print axioms PathShares.norm
#print axioms PathShares.cost
#print axioms PathShares.constraints
#print axioms PathShares.operational
#print axioms PathShares.pointwise
#print axioms PathShares.impossible
#print axioms PathShares.submittedPlan
#print axioms PathShares.separation
