import WholeReference
import PlanGraph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open WholeReference
noncomputable section
set_option maxHeartbeats 1400000

-- A necessary fragment of the original mucon, weaker than C².
def PossibleLink : Prop := ∃ (μ : ℝ → ℝ) (l : ℝ),
  0 < l ∧ Differentiable ℝ μ ∧ (∀ v, 0 ≤ μ v ∧ μ v ≤ 1) ∧ ∀ v, l ≤ deriv μ v
theorem noLink : ¬ PossibleLink := by
  rintro ⟨μ,l,hl,hμ,hb,hs⟩
  have hlen : 0 < 2 / l := by positivity
  obtain ⟨x,_,he⟩ := exists_deriv_eq_slope μ hlen hμ.continuous.continuousOn hμ.differentiableOn
  have hg := hs x
  rw [he, sub_zero] at hg
  have ht := (le_div_iff hlen).mp hg
  have heq : l * (2 / l) = 2 := by field_simp [ne_of_gt hl]
  rw [heq] at ht
  linarith [(hb 0).1,(hb (2 / l)).2]

-- One product, one period, a single history and outcome, valid probability
-- zero, one deterministic menu. All expectations are point evaluations.
def prm : Parameter := ⟨1,1,0,1,Unit,Unit⟩
def dat : Input prm where
  low := 0
  high := 1
  gap := 1
  bound := 1
  link := fun _ => 0
  viewProb := fun _ => 1
  bias := fun _ => 0
  slope := fun _ => 0
  coeff := fun _ _ => 0
  cluster := fun _ => ⟨0,Nat.zero_lt_succ 0⟩
  openingInfo := fun _ _ => ()
  view := fun _ _ => ⟨0,Nat.zero_lt_succ 0⟩
  context := fun _ _ _ _ => 0
  expect := fun _ f => f ()
def pln : Plan prm := ⟨fun _ _ => 0⟩
theorem accepted : (model prm).accepts dat := by
  unfold dat model prm
  dsimp
  norm_num [Fin.forall_fin_one,Fin.exists_fin_one]
theorem attainable : PlanGraph.Reachable (model prm) dat pln 0 := by
  refine ⟨pln,?_,rfl,?_⟩
  · unfold pln dat model prm
    dsimp
    norm_num
  · unfold pln dat model prm
    dsimp
    norm_num

-- There can be no total input map from accepted reference data to the
-- source domain, irrespective of how the auxiliary fields are chosen.
theorem noTotalEncoding :
    ¬ (∀ p : Parameter, ∀ d : Input p, (model p).accepts d → PossibleLink) :=
  fun h => noLink (h prm dat accepted)

-- This rules out equivalence for every candidate graph whose reachable
-- points lift to valid original instances. It makes no claims about a
-- candidate which merely stores the input restriction in accepts.
theorem verified
    (candidate : ∀ p : Parameter, ModelJudge.Model (Input p) (Plan p) (Value p))
    (lifts : ∀ p d plan value, (model p).accepts d →
       PlanGraph.Reachable (candidate p) d plan value → PossibleLink) :
    ¬ (∀ p : Parameter, PlanGraph.Equivalent (model p) (candidate p)) := by
  intro eq
  exact noLink (lifts prm dat pln 0 accepted ((eq prm).2 dat accepted pln 0 |>.mp attainable))
end
#print axioms noLink
#print axioms noTotalEncoding
#print axioms verified
