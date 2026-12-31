import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- The reference evaluates bounds at every history. The archived candidate
   tests wages on paths of full measure. Choose a two-point history and a
   probability concentrated at true, so that those tests can be separated.
   This is an admitted abstract input. It is not a Brownian sample space. -/
namespace History510
open WholeReference
noncomputable section
set_option maxHeartbeats 3600000
set_option autoImplicit false
abbrev p : Parameter := ⟨Bool⟩
def data : Input p where
  thetaGood := 2
  thetaBad := 1
  probGood := 1/2
  probBad := 1/2
  reservation := 0
  discount := 1
  volatility := 1
  wageCap := 1
  effortMax := 1
  utility := id
  effortCost := id
  observed := fun _ => True
  progressive := fun _ => True
  normalized := fun _ _ _ u => u true

def plan : Plan p where
  hireBoth := True
  goodWage := fun w => if w = true then 0 else 2
  goodEffort := fun _ => 0
  badWage := fun _ => 0
  badEffort := fun _ => 0

def paths (s : Bool → Prop) := s true
def integral0 (_ : Bool → ℝ) (_ : Bool) := (0:ℝ)
def finite (_ : Bool → ℝ) := True
def zeros (_ _ _ : Bool) : ℝ := 0

theorem admitted : (model p).accepts data := by norm_num [model,data]
theorem external : externalInputs p data true paths integral0 integral0 finite := by
  refine ⟨?_,?_,?_⟩
  · norm_num [data]
  · norm_num [data]
  · exact fun _ _ h => ⟨h.2.1,fun _ _ => le_rfl⟩

theorem included : submittedPairs p data true paths integral0 integral0 finite plan 0 := by
  refine ⟨⟨plan,zeros,zeros,zeros⟩,?_,rfl,?_⟩
  · norm_num [feasibleRows,p,plan,paths,integral0,finite,data,zeros]
    have nn : ∀ v : p.History → ℝ, v true = 0 ∨ v true = 1 → 0 ≤ v true := by
      intro v h
      rcases h with h | h <;> norm_num [h]
    exact ⟨rfl,nn,rfl,nn⟩
  · norm_num [modelValue,plan,zeros,data]

theorem excluded : ¬ PlanGraph.Reachable (model p) data plan 0 := by
  rintro ⟨x,hx,h,_⟩
  change x = plan at h
  subst x
  have bound := (hx.1.1.2.2.2 false).2
  norm_num [plan,data] at bound

theorem separated : ¬ samePairs p data true paths integral0 integral0 finite := by
  intro h
  exact excluded (((h admitted).2 plan 0).mp included)
end
end History510
open History510
theorem strictReview :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      ∃ a b c e f, externalInputs p d a b c e f ∧ ¬ samePairs p d a b c e f :=
  ⟨p,data,admitted,_,_,_,_,_,external,separated⟩
#print axioms History510.included
#print axioms History510.excluded
#print axioms strictReview

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4, externalInputs p d aux0 aux1 aux2 aux3 aux4 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 :=
  strictReview
#print axioms extensionWitness
