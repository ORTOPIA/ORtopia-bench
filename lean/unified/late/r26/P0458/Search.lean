
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
-- Audited reusable declarations from the r19 local typed submission.

namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge



namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  types : Nat
  extraOutcomes : Nat
abbrev Public (p : Parameter) := Fin p.types
abbrev Outcome (p : Parameter) := Fin (p.extraOutcomes+1)
inductive First | accept | probe | reject deriving DecidableEq
structure Volumes (p : Parameter) where
  direct : Public p → ℝ
  probe : Public p → ℝ
  reject : Public p → ℝ
  hire : Public p → Outcome p → ℝ
  decline : Public p → Outcome p → ℝ
structure Input (p : Parameter) where
  typeProb : Public p → ℝ
  outcomeProb : Public p → Outcome p → ℝ
  reward : Public p → Outcome p → ℝ
  resource : Nat
  probes : Nat
  arrivals : Public p → ℝ
  -- Public types and private reward outcomes along a run, in chronological order.
  realized : List (Public p × Outcome p)
structure Choices (p : Parameter) where
  first : Public p → First
  second : Public p → Outcome p → Bool
structure Submission (p : Parameter) where
  volume : Volumes p
  -- One set of decisions per period; each first-stage rule sees only the public type.
  policy : Nat → Nat → Nat → Choices p
structure Decision (p : Parameter) extends Submission p where
  -- Solved before observing this period's type; reused by the second-stage choice.
  solution : Nat → Nat → Nat → Volumes p
abbrev Value (_ : Parameter) := ℝ

def feasibleLP {p : Parameter} (d : Input p) (h b : Nat) (z : Public p → ℝ) (x : Volumes p) : Prop :=
  (∑ j, x.direct j) + (∑ j, ∑ k, x.hire j k) ≤ h ∧ (∑ j, x.probe j) ≤ b ∧
  ∀ j, 0 ≤ x.direct j ∧ 0 ≤ x.probe j ∧ 0 ≤ x.reject j ∧
    x.direct j+x.probe j+x.reject j=z j ∧ ∀ k,
    0 ≤ x.hire j k ∧ 0 ≤ x.decline j k ∧ x.hire j k+x.decline j k=d.outcomeProb j k*x.probe j
def obj {p : Parameter} (d : Input p) (x : Volumes p) : ℝ :=
  (∑ j, ∑ k, d.reward j k*x.hire j k) + ∑ j, (∑ k, d.reward j k*d.outcomeProb j k)*x.direct j
def best {p : Parameter} (d : Input p) (h b : Nat) (z : Public p → ℝ) (x : Volumes p) :=
  feasibleLP d h b z x ∧ ∀ y, feasibleLP d h b z y → obj d y ≤ obj d x
def firstScore {p : Parameter} (x : Volumes p) (j : Public p) : First → ℝ
  | .accept => x.direct j
  | .probe => x.probe j
  | .reject => x.reject j
def policyRule {p : Parameter} (d : Input p) (x : Decision p) (t h b : Nat) :=
  let u := x.policy t h b
  let y := x.solution t h b
  best d h b (fun j => (t:ℝ)*d.typeProb j) y ∧ ∀ j,
    (∀ a, firstScore y j a ≤ firstScore y j (u.first j)) ∧
    (u.first j=.probe → ∀ k, if u.second j k then y.decline j k ≤ y.hire j k else y.hire j k ≤ y.decline j k)

-- Evaluating a policy keeps all argmax ties. An infeasible spending choice is
-- recorded as an undefined trajectory, never silently converted to a rejection.
def run {p : Parameter} (d : Input p) (policy : Nat → Nat → Nat → Choices p) :
    List (Public p × Outcome p) → Nat → Nat → Option ℝ
  | [], _, _ => some 0
  | (j,k)::rest,h,b =>
    let u := policy (rest.length+1) h b
    match u.first j with
    | .reject => run d policy rest h b
    | .accept => if h=0 then none else (run d policy rest (h-1) b).map (d.reward j k+·)
    | .probe => if b=0 then none else if u.second j k then
        (if h=0 then none else (run d policy rest (h-1) (b-1)).map (d.reward j k+·))
      else run d policy rest h (b-1)

-- Offline knows the remaining public types, never the next reward outcome before probing.
def offline {p : Parameter} (d : Input p) : List (Public p) → Nat → Nat → ℝ
  | [], _, _ => 0
  | j::rest,h,b =>
    let reject := offline d rest h b
    let direct := if h=0 then reject else (∑ k, d.outcomeProb j k*d.reward j k) + offline d rest (h-1) b
    let probe := if b=0 then reject else ∑ k, d.outcomeProb j k *
      (if h=0 then offline d rest h (b-1) else max (offline d rest h (b-1)) (d.reward j k+offline d rest (h-1) (b-1)))
    max reject (max direct probe)

def lpValue {p : Parameter} (d : Input p) (h b : Nat) (z : Public p → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y, feasibleLP d h b z y ∧ obj d y=r}
def halfValue {p : Parameter} (d : Input p) (future : List (Public p)) (h b : Nat)
    (j : Public p) (k : Outcome p) (first : First) : ℝ :=
  let counts := fun i => ((future.filter fun v => v=i).length : ℝ)
  let reject := lpValue d h b counts
  match first with
  | .accept => d.reward j k+reject
  | .reject => reject
  | .probe => if h=0 then reject else max reject (d.reward j k+lpValue d (h-1) b counts)
structure Plan (p : Parameter) extends Submission p where
  collected : Option ℝ
  benchmark : ℝ
  conditionalRelaxation : List (Public p) → Nat → Nat → Public p → Outcome p → First → ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  -- The public statement counts listed subtypes, including zero-probability entries.
  accepts := fun d => 0 < d.realized.length ∧ (∑ j, d.typeProb j)=1 ∧ ∀ j, 0 ≤ d.typeProb j ∧ 0 ≤ d.arrivals j ∧
    (∀ k, 0 ≤ d.outcomeProb j k) ∧ (∑ k, d.outcomeProb j k)=1 ∧
    StrictMono (d.reward j) ∧ 0 < d.reward j (Fin.last _)
  feasible := fun d x => feasibleLP d d.resource d.probes d.arrivals x.volume ∧
    ∀ t h b, 1 ≤ t → t ≤ d.realized.length → h ≤ d.resource → b ≤ d.probes → policyRule d x t h b
  observe := fun d x =>
    { toSubmission := x.toSubmission
      collected := run d x.policy d.realized d.resource d.probes
      benchmark := offline d (d.realized.map Prod.fst) d.resource d.probes
      conditionalRelaxation := halfValue d }
  value := fun d x => obj d x.volume
  sense := .max

end
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => ((GPlan p) × (((Nat) → ((Nat) → ((Nat) → (WholeReference.Volumes p)))) × (((Nat) → (Nat)) × (((Nat) → (Nat)) × ((Nat) → ((Nat) → ((Nat) → (ℝ))))))))
  accepts := fun _ => True
  feasible := fun d x => (((∀ v4 : (Fin (WholeReference.Parameter.types p)), ((((WholeReference.Volumes.direct (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Volumes.probe (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Volumes.reject (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) ≥ ((0) : (ℝ))) ∧ (((((WholeReference.Volumes.direct (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) + ((WholeReference.Volumes.probe (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4)) + ((WholeReference.Volumes.reject (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4)) = ((WholeReference.Input.arrivals d) v4)) ∧ (∀ v70 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((((WholeReference.Volumes.hire (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) v70) ≥ ((0) : (ℝ))) ∧ ((((WholeReference.Volumes.decline (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) v70) ≥ ((0) : (ℝ))) ∧ (((((WholeReference.Volumes.hire (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) v70) + (((WholeReference.Volumes.decline (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4) v70)) = (((WholeReference.Input.outcomeProb d) v4 v70) * ((WholeReference.Volumes.probe (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v4))))))) ∧ ((∑ v137 : (Fin (WholeReference.Parameter.types p)), (((WholeReference.Volumes.direct (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v137) + (∑ v149 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Volumes.hire (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v137) v149)))) ≤ (↑((WholeReference.Input.resource d)) : (ℝ))) ∧ ((∑ v169 : (Fin (WholeReference.Parameter.types p)), ((WholeReference.Volumes.probe (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v169)) ≤ (↑((WholeReference.Input.probes d)) : (ℝ)))) ∧ ((((Prod.fst (Prod.snd (Prod.snd x))) (List.length (WholeReference.Input.realized d))) = (WholeReference.Input.resource d)) ∧ (((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) (List.length (WholeReference.Input.realized d))) = (WholeReference.Input.probes d))) ∧ (∀ v208 : (Fin (List.length (WholeReference.Input.realized d))), (((∀ v215 : (Fin (WholeReference.Parameter.types p)), ((((WholeReference.Volumes.direct ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Volumes.probe ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Volumes.reject ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) ≥ ((0) : (ℝ))) ∧ (((((WholeReference.Volumes.direct ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) + ((WholeReference.Volumes.probe ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215)) + ((WholeReference.Volumes.reject ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215)) = ((↑(((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) : (ℝ)) * ((WholeReference.Input.typeProb d) v215))) ∧ (∀ v464 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((((WholeReference.Volumes.hire ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) v464) ≥ ((0) : (ℝ))) ∧ ((((WholeReference.Volumes.decline ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) v464) ≥ ((0) : (ℝ))) ∧ (((((WholeReference.Volumes.hire ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) v464) + (((WholeReference.Volumes.decline ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215) v464)) = (((WholeReference.Input.outcomeProb d) v215 v464) * ((WholeReference.Volumes.probe ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v215))))))) ∧ ((∑ v676 : (Fin (WholeReference.Parameter.types p)), (((WholeReference.Volumes.direct ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v676) + (∑ v717 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Volumes.hire ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v676) v717)))) ≤ (↑(((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)))) : (ℝ))) ∧ ((∑ v775 : (Fin (WholeReference.Parameter.types p)), ((WholeReference.Volumes.probe ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v775)) ≤ (↑(((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)))) : (ℝ)))) ∧ (∀ v829 : (WholeReference.Volumes p), (((∀ v834 : (Fin (WholeReference.Parameter.types p)), ((((WholeReference.Volumes.direct v829) v834) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Volumes.probe v829) v834) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Volumes.reject v829) v834) ≥ ((0) : (ℝ))) ∧ (((((WholeReference.Volumes.direct v829) v834) + ((WholeReference.Volumes.probe v829) v834)) + ((WholeReference.Volumes.reject v829) v834)) = ((↑(((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) : (ℝ)) * ((WholeReference.Input.typeProb d) v834))) ∧ (∀ v891 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((((WholeReference.Volumes.hire v829) v834) v891) ≥ ((0) : (ℝ))) ∧ ((((WholeReference.Volumes.decline v829) v834) v891) ≥ ((0) : (ℝ))) ∧ (((((WholeReference.Volumes.hire v829) v834) v891) + (((WholeReference.Volumes.decline v829) v834) v891)) = (((WholeReference.Input.outcomeProb d) v834 v891) * ((WholeReference.Volumes.probe v829) v834))))))) ∧ ((∑ v943 : (Fin (WholeReference.Parameter.types p)), (((WholeReference.Volumes.direct v829) v943) + (∑ v952 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Volumes.hire v829) v943) v952)))) ≤ (↑(((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)))) : (ℝ))) ∧ ((∑ v978 : (Fin (WholeReference.Parameter.types p)), ((WholeReference.Volumes.probe v829) v978)) ≤ (↑(((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)))) : (ℝ)))) → ((∑ v1001 : (Fin (WholeReference.Parameter.types p)), (∑ v1005 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Input.reward d) v1001 v1005) * ((((WholeReference.Input.outcomeProb d) v1001 v1005) * ((WholeReference.Volumes.direct ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v1001)) + (((WholeReference.Volumes.hire ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v208))))) v1001) v1005))))) ≥ (∑ v1098 : (Fin (WholeReference.Parameter.types p)), (∑ v1102 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Input.reward d) v1098 v1102) * ((((WholeReference.Input.outcomeProb d) v1098 v1102) * ((WholeReference.Volumes.direct v829) v1098)) + (((WholeReference.Volumes.hire v829) v1098) v1102)))))))))) ∧ (∀ v1131 : (Fin (List.length (WholeReference.Input.realized d))), (∀ v1136 : (WholeReference.First), ((if (((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))) = (WholeReference.First.accept)) then ((WholeReference.Volumes.direct ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))) else (if (((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))) = (WholeReference.First.probe)) then ((WholeReference.Volumes.probe ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))) else ((WholeReference.Volumes.reject ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))))) ≥ (if (v1136 = (WholeReference.First.accept)) then ((WholeReference.Volumes.direct ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))) else (if (v1136 = (WholeReference.First.probe)) then ((WholeReference.Volumes.probe ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131))) else ((WholeReference.Volumes.reject ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1131))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1131)))))))) ∧ (∀ v1475 : (Fin (List.length (WholeReference.Input.realized d))), ((((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1475))) = (WholeReference.First.probe)) → (if (((WholeReference.Choices.second ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1475)) (Prod.snd (List.get (WholeReference.Input.realized d) v1475))) = (true)) then ((((WholeReference.Volumes.hire ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1475))) (Prod.snd (List.get (WholeReference.Input.realized d) v1475))) ≥ (((WholeReference.Volumes.decline ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1475))) (Prod.snd (List.get (WholeReference.Input.realized d) v1475)))) else ((((WholeReference.Volumes.decline ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1475))) (Prod.snd (List.get (WholeReference.Input.realized d) v1475))) ≥ (((WholeReference.Volumes.hire ((Prod.fst (Prod.snd x)) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1475))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1475))) (Prod.snd (List.get (WholeReference.Input.realized d) v1475))))))) ∧ (∀ v1759 : (Fin (List.length (WholeReference.Input.realized d))), ((((↑(((Prod.fst (Prod.snd (Prod.snd x))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)) - ((1) : (Nat))))) : (ℝ)) + (if ((((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1759))) = (WholeReference.First.accept)) ∨ ((((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1759))) = (WholeReference.First.probe)) ∧ (((WholeReference.Choices.second ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1759)) (Prod.snd (List.get (WholeReference.Input.realized d) v1759))) = (true)))) then ((1) : (ℝ)) else ((0) : (ℝ)))) = (↑(((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)))) : (ℝ))) ∧ (((↑(((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)) - ((1) : (Nat))))) : (ℝ)) + (if (((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759))))) (Prod.fst (List.get (WholeReference.Input.realized d) v1759))) = (WholeReference.First.probe)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = (↑(((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v1759)))) : (ℝ))))) ∧ ((WholeReference.Plan.collected (Prod.fst x)) = (Option.some (∑ v2029 : (Fin (List.length (WholeReference.Input.realized d))), (if ((((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029))))) (Prod.fst (List.get (WholeReference.Input.realized d) v2029))) = (WholeReference.First.accept)) ∨ ((((WholeReference.Choices.first ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029))))) (Prod.fst (List.get (WholeReference.Input.realized d) v2029))) = (WholeReference.First.probe)) ∧ (((WholeReference.Choices.second ((WholeReference.Submission.policy (WholeReference.Plan.toSubmission (Prod.fst x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029)) ((Prod.fst (Prod.snd (Prod.snd x))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029))) ((Prod.fst (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2029))))) (Prod.fst (List.get (WholeReference.Input.realized d) v2029)) (Prod.snd (List.get (WholeReference.Input.realized d) v2029))) = (true)))) then ((WholeReference.Input.reward d) (Prod.fst (List.get (WholeReference.Input.realized d) v2029)) (Prod.snd (List.get (WholeReference.Input.realized d) v2029))) else ((0) : (ℝ)))))) ∧ (∀ v2187 : (Nat), (∀ v2189 : (Nat), (((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (0) v2187 v2189) = ((0) : (ℝ))))) ∧ (∀ v2204 : (Fin (List.length (WholeReference.Input.realized d))), (∀ v2209 : (Nat), (∀ v2211 : (Nat), ((((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) ((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) v2209 v2211) = (max ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) v2209 v2211) (max (if (v2209 > (0)) then (∑ v2253 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Input.outcomeProb d) (Prod.fst (List.get (WholeReference.Input.realized d) v2204)) v2253) * (((WholeReference.Input.reward d) (Prod.fst (List.get (WholeReference.Input.realized d) v2204)) v2253) + ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) (v2209 - ((1) : (Nat))) v2211)))) else ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) v2209 v2211)) (if (v2211 > (0)) then (∑ v2323 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Input.outcomeProb d) (Prod.fst (List.get (WholeReference.Input.realized d) v2204)) v2323) * (if (v2209 > (0)) then (max (((WholeReference.Input.reward d) (Prod.fst (List.get (WholeReference.Input.realized d) v2204)) v2323) + ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) (v2209 - ((1) : (Nat))) (v2211 - ((1) : (Nat))))) ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) v2209 (v2211 - ((1) : (Nat))))) else ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) v2209 (v2211 - ((1) : (Nat))))))) else ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (((List.length (WholeReference.Input.realized d)) - (Fin.val v2204)) - ((1) : (Nat))) v2209 v2211))))) ∧ ((WholeReference.Plan.benchmark (Prod.fst x)) = ((Prod.snd (Prod.snd (Prod.snd (Prod.snd x)))) (List.length (WholeReference.Input.realized d)) (WholeReference.Input.resource d) (WholeReference.Input.probes d))))))))
  observe := fun d x => (Prod.fst x)
  value := fun d x => (∑ v2461 : (Fin (WholeReference.Parameter.types p)), (∑ v2465 : (Fin ((WholeReference.Parameter.extraOutcomes p) + (1))), (((WholeReference.Input.reward d) v2461 v2465) * ((((WholeReference.Input.outcomeProb d) v2461 v2465) * ((WholeReference.Volumes.direct (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v2461)) + (((WholeReference.Volumes.hire (WholeReference.Submission.volume (WholeReference.Plan.toSubmission (Prod.fst x)))) v2461) v2465)))))
  sense := ModelJudge.Sense.max
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Topology.Algebra.Order.Compact
-- import Mathlib.Topology.Algebra.Monoid
open WholeReference
open scoped BigOperators
namespace Probe
set_option maxHeartbeats 200000
set_option maxRecDepth 1600
variable {p : GParam}
abbrev Step (p : GParam) := Public p × Outcome p
abbrev Book := ℕ → ℕ
abbrev Oracle := ℕ → ℕ → ℕ → ℝ
abbrev ChoicesAt (p : GParam) := ℕ → ℕ → ℕ → Choices p
abbrev Allocation (p : GParam) := ℕ → ℕ → ℕ → Volumes p
abbrev Data (p : GParam) := Plan p × Allocation p × Book × Book × Oracle

def lp (d : Input p) (h b : ℕ) (z : Public p → ℝ) (x : Volumes p) :=
  (∀ j, x.direct j ≥ 0 ∧ x.probe j ≥ 0 ∧ x.reject j ≥ 0 ∧
      x.direct j+x.probe j+x.reject j=z j ∧
      ∀ k, x.hire j k ≥ 0 ∧ x.decline j k ≥ 0 ∧
        x.hire j k+x.decline j k = d.outcomeProb j k*x.probe j) ∧
  (∑ j, (x.direct j + ∑ k, x.hire j k)) ≤ h ∧ (∑ j, x.probe j) ≤ b
def score (d : Input p) (x : Volumes p) :=
  ∑ j, ∑ k, d.reward j k * (d.outcomeProb j k * x.direct j + x.hire j k)
def forecast (d : Input p) (t : ℕ) := fun j => (t:ℝ)*d.typeProb j
def solved (d : Input p) (t h b : ℕ) (x : Volumes p) :=
  lp d h b (forecast d t) x ∧ ∀ y, lp d h b (forecast d t) y → score d x ≥ score d y
def rank (y : Volumes p) (j : Public p) (a : First) :=
  if a = .accept then y.direct j else if a = .probe then y.probe j else y.reject j
def wins (y : Volumes p) (j : Public p) (a : First) :=
  ∀ c, rank y j a ≥ rank y j c
def hires (y : Volumes p) (z : Step p) (a : Bool) :=
  if a then y.hire z.1 z.2 ≥ y.decline z.1 z.2 else y.decline z.1 z.2 ≥ y.hire z.1 z.2
abbrev yes (u : Choices p) (z : Step p) :=
  u.first z.1 = .accept ∨ (u.first z.1 = .probe ∧ u.second z.1 z.2 = true)
def budget (h b : Book) (t : ℕ) (u : Choices p) (z : Step p) :=
  ((h (t-1):ℝ)+(if yes u z then 1 else 0) = (h t:ℝ)) ∧
  ((b (t-1):ℝ)+(if u.first z.1 = .probe then 1 else 0) = (b t:ℝ))
def paid (d : Input p) (u : Choices p) (z : Step p) :=
  if yes u z then d.reward z.1 z.2 else 0
def total (d : Input p) (u : ChoicesAt p) (l : List (Step p)) (h b : Book) :=
  ∑ i : Fin l.length,
    let t := l.length-i.val
    paid d (u t (h t) (b t)) (l.get i)
def bell (d : Input p) (v : Oracle) (t : ℕ) (j : Public p) (h b : ℕ) :=
  let r := v (t-1) h b
  v t h b = max r (max
    (if h>0 then ∑ k, d.outcomeProb j k * (d.reward j k + v (t-1) (h-1) b) else r)
    (if b>0 then ∑ k, d.outcomeProb j k * (if h>0 then max (d.reward j k+v (t-1) (h-1) (b-1))
      (v (t-1) h (b-1)) else v (t-1) h (b-1)) else r))
def rows (d : Input p) (x : Data p) :=
  let l := d.realized
  let h := x.2.2.1
  let b := x.2.2.2.1
  let z := x.2.2.2.2
  let u := x.1.policy
  let y := x.2.1
  lp d d.resource d.probes d.arrivals x.1.volume ∧
  (h l.length=d.resource ∧ b l.length=d.probes) ∧
  (∀ i : Fin l.length, let t := l.length-i.val
                       solved d t (h t) (b t) (y t (h t) (b t))) ∧
  (∀ i : Fin l.length, let t := l.length-i.val
                       wins (y t (h t) (b t)) (l.get i).1 ((u t (h t) (b t)).first (l.get i).1)) ∧
  (∀ i : Fin l.length, let t := l.length-i.val
                       let a := u t (h t) (b t)
                       a.first (l.get i).1 = .probe → hires (y t (h t) (b t)) (l.get i)
                         (a.second (l.get i).1 (l.get i).2)) ∧
  (∀ i : Fin l.length, let t := l.length-i.val
                       budget h b t (u t (h t) (b t)) (l.get i)) ∧
  x.1.collected = some (total d u l h b) ∧
  (∀ H B, z 0 H B = 0) ∧
  ∀ i : Fin l.length, ∀ H B, bell d z (l.length-i.val) (l.get i).1 H B ∧
      x.1.benchmark=z l.length d.resource d.probes

lemma verbatim (d : Input p) (x : Data p) :
    (submitted p).feasible d x ↔ rows d x := Iff.rfl
lemma score_eq (d : Input p) (x : Volumes p) : score d x = obj d x := by
  unfold score obj
  simp only [mul_add,←mul_assoc,Finset.sum_add_distrib,Finset.sum_mul]
  rw [add_comm]
lemma lp_eq (d : Input p) (h b : ℕ) (z : Public p → ℝ) (x : Volumes p) :
    lp d h b z x ↔ feasibleLP d h b z x := by
  unfold lp feasibleLP
  rw [Finset.sum_add_distrib]
  exact ⟨fun ⟨a,c,m⟩ => ⟨c,m,a⟩,fun ⟨c,m,a⟩ => ⟨a,c,m⟩⟩
lemma solved_eq (d : Input p) (t h b : ℕ) (x : Volumes p) :
    solved d t h b x ↔ best d h b (forecast d t) x := by
  simp only [solved,lp_eq,score_eq,best,ge_iff_le]
lemma rank_eq (x : Volumes p) (j : Public p) (a : First) :
    rank x j a = firstScore x j a := by cases a <;> rfl


abbrev J (p : GParam) := Public p → ℝ
abbrev JK (p : GParam) := Public p → Outcome p → ℝ
abbrev Box (p : GParam) := J p × J p × J p × JK p × JK p
def unpack (x : Box p) : Volumes p := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
lemma both {f g : Box p → Prop} (h : IsClosed {x | f x}) (k : IsClosed {x | g x}) :
    IsClosed {x | f x ∧ g x} := h.inter k
lemma each {α : Type} {f : Box p → α → Prop} (h : ∀ i, IsClosed {x | f x i}) :
    IsClosed {x | ∀ i, f x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h
lemma closed (d : Input p) (h b : ℕ) (z : J p) :
    IsClosed {x : Box p | feasibleLP d h b z (unpack x)} := by
  simp only [feasibleLP,unpack]
  refine both (isClosed_le ?_ continuous_const)
    (both (isClosed_le ?_ continuous_const)
      (each fun j => both (isClosed_le continuous_const ?_) (both (isClosed_le continuous_const ?_)
      (both (isClosed_le continuous_const ?_) (both (isClosed_eq ?_ continuous_const)
      (each fun k => both (isClosed_le continuous_const ?_) (both (isClosed_le continuous_const ?_)
        (isClosed_eq ?_ ?_))))))))
  · exact (continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_fst).add
      (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
        (continuous_apply k).comp ((continuous_apply i).comp continuous_snd.snd.snd.fst))
  · exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_snd.fst
  · exact (continuous_apply j).comp continuous_fst
  · exact (continuous_apply j).comp continuous_snd.fst
  · exact (continuous_apply j).comp continuous_snd.snd.fst
  · exact (((continuous_apply j).comp continuous_fst).add
      ((continuous_apply j).comp continuous_snd.fst)).add ((continuous_apply j).comp continuous_snd.snd.fst)
  · exact (continuous_apply k).comp ((continuous_apply j).comp continuous_snd.snd.snd.fst)
  · exact (continuous_apply k).comp ((continuous_apply j).comp continuous_snd.snd.snd.snd)
  · exact ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd.snd.snd.fst)).add
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd.snd.snd.snd))
  · exact continuous_const.mul ((continuous_apply j).comp continuous_snd.fst)
lemma feasibleCompact {d : Input p} (hd : (gold p).accepts d) (h b : ℕ) (z : J p) :
    IsCompact {x : Box p | feasibleLP d h b z (unpack x)} := by
  let lim : JK p := fun j k => d.outcomeProb j k*z j
  let hi : Box p := (z,z,z,lim,lim)
  refine (isCompact_Icc (a:=(0:Box p)) (b:=hi)).of_isClosed_subset (closed _ _ _ _) ?_
  intro x hx
  have c (j : Public p) : 0 ≤ x.1 j ∧ 0 ≤ x.2.1 j ∧ 0 ≤ x.2.2.1 j ∧
      x.1 j + x.2.1 j + x.2.2.1 j = z j := by
    obtain ⟨a,b,c,m,_⟩ := hx.2.2 j
    exact ⟨a,b,c,m⟩
  have l (j : Public p) (k : Outcome p) := (hx.2.2 j).2.2.2.2 k
  have w (j : Public p) : x.2.1 j ≤ z j := by obtain ⟨a,b,c,m⟩ := c j;linarith
  have y (j : Public p) (k : Outcome p) : x.2.2.2.1 j k ≤ lim j k ∧ x.2.2.2.2 j k ≤ lim j k := by
    have he := l j k
    dsimp only [unpack] at he
    have hb : d.outcomeProb j k*x.2.1 j ≤ lim j k := mul_le_mul_of_nonneg_left (w j) ((hd.2.2 j).2.2.1 k)
    constructor <;> linarith [he.1,he.2.1,he.2.2]
  exact ⟨⟨fun j => (c j).1,fun j => (c j).2.1,fun j => (c j).2.2.1,
      fun j k => (l j k).1, fun j k => (l j k).2.1⟩,
    fun j => show x.1 j ≤ z j by obtain ⟨a,b,c,m⟩ := c j;linarith,
    w,fun j => show x.2.2.1 j ≤ z j by obtain ⟨a,b,c,m⟩ := c j;linarith,
    fun j k => (y j k).1,fun j k => (y j k).2⟩
lemma optimal {d : Input p} (hd : (gold p).accepts d) (t h b : ℕ) :
    ∃ y, solved d t h b y := by
  have hn : {x : Box p | feasibleLP d h b (forecast d t) (unpack x)}.Nonempty := by
    refine ⟨(0,0,forecast d t,0,0),?_⟩
    have a (j : Public p) : 0 ≤ forecast d t j := mul_nonneg (Nat.cast_nonneg _) (hd.2.2 j).1
    simp [feasibleLP,unpack,a]
  have hc : Continuous (fun x : Box p => obj d (unpack x)) := by
    unfold obj unpack
    exact (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
        continuous_const.mul ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd.snd.snd.fst))).add
      (continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply i).comp continuous_fst))
  obtain ⟨x,hx,hh⟩ := (feasibleCompact hd h b (forecast d t)).exists_isMaxOn hn hc.continuousOn
  exact ⟨unpack x,(solved_eq _ _ _ _ _).mpr ⟨hx, fun y hy =>
    @hh (y.direct,y.probe,y.reject,y.hire,y.decline) hy⟩⟩

lemma winner (x : Volumes p) (j : Public p) : ∃ a, wins x j a := by
  by_cases h : x.direct j ≤ x.probe j
  · by_cases g : x.probe j ≤ x.reject j
    · exact ⟨.reject,fun c => by cases c <;> simp [rank,h,g,h.trans g]⟩
    · exact ⟨.probe,fun c => by cases c <;> simp [rank,h,le_of_not_ge g]⟩
  · by_cases g : x.direct j ≤ x.reject j
    · exact ⟨.reject,fun c => by cases c <;> simp [rank,(le_of_not_ge h).trans g,g]⟩
    · exact ⟨.accept,fun c => by cases c <;> simp [rank,le_of_not_ge h,le_of_not_ge g]⟩


def localRule (y : Volumes p) (u : Choices p) (z : Step p) :=
  wins y z.1 (u.first z.1) ∧ (u.first z.1 = .probe → hires y z (u.second z.1 z.2))
def complete (y : Volumes p) (u : Choices p) : Choices p where
  first := fun j => if wins y j (u.first j) then u.first j else Classical.choose (winner y j)
  second := fun j k =>
    if hires y (j,k) (u.second j k) then u.second j k else !u.second j k
lemma completes (y : Volumes p) (u : Choices p) (z : Step p) :
    localRule y (complete y u) z := by
  constructor
  · unfold complete
    dsimp only
    split
    · assumption
    · exact Classical.choose_spec (winner _ _)
  · intro _
    unfold complete
    dsimp only
    split
    · assumption
    · rename_i h
      cases e : u.second z.1 z.2 <;> simp [hires,e] at h ⊢ <;> exact h.le
def same (u v : Choices p) (z : Step p) :=
  u.first z.1 = v.first z.1 ∧ (u.first z.1 = .probe → u.second z.1 z.2 = v.second z.1 z.2)
lemma stable {y : Volumes p} {u : Choices p} {z : Step p} (h : localRule y u z) :
    same u (complete y u) z := by
  exact ⟨(if_pos h.1).symm,fun e => (if_pos (h.2 e)).symm⟩
def full (d : Input p) (v : Decision p) :=
  ∀ t h b, 1 ≤ t → t ≤ d.realized.length → h ≤ d.resource → b ≤ d.probes →
    solved d t h b (v.solution t h b) ∧ ∀ z, localRule (v.solution t h b) (v.policy t h b) z
lemma full_iff (d : Input p) (v : Decision p) :
    (gold p).feasible d v ↔ lp d d.resource d.probes d.arrivals v.volume ∧ full d v := by
  simp only [full,solved_eq,lp_eq]
  constructor
  · rintro ⟨h,hw⟩
    refine ⟨h,fun t r b ht hx hr hb => ?_⟩
    obtain ⟨hs,hc⟩ := hw t r b ht hx hr hb
    refine ⟨hs,fun z => ⟨?_,fun he => (hc _).2 he z.2⟩⟩
    exact fun a => by simp only [rank_eq]; exact (hc _).1 a
  · rintro ⟨h,hw⟩
    refine ⟨h,fun t r b ht hx hr hb => ?_⟩
    obtain ⟨hs,hc⟩ := hw t r b ht hx hr hb
    refine ⟨hs,fun j => ⟨?_,fun he k => (hc (j,k)).2 he⟩⟩
    intro a
    have e := (hc (j,0)).1 a
    simp only [rank_eq] at e
    exact e
def solution {d : Input p} (hd : (gold p).accepts d) (y : Allocation p) : Allocation p :=
  fun t h b => if solved d t h b (y t h b) then y t h b else (optimal hd t h b).choose
def extend {d : Input p} (hd : (gold p).accepts d) (x : Plan p) (y : Allocation p) : Decision p :=
  ⟨⟨x.volume, fun t h b => complete (solution hd y t h b) (x.policy t h b)⟩,solution hd y⟩
lemma fullExtension {d : Input p} (hd : (gold p).accepts d) (x : Plan p) (y : Allocation p) :
    full d (extend hd x y) := by
  intro t h b _ _ _ _
  refine ⟨?_,completes _ _⟩
  change solved d t h b (solution hd y t h b)
  unfold solution
  split
  · assumption
  · exact (optimal hd _ _ _).choose_spec

def recurrence (d : Input p) (l : List (Step p)) (z : Oracle) :=
  (∀ h b, z 0 h b = 0) ∧
  ∀ i : Fin l.length, ∀ h b, bell d z (l.length-i.val) (l.get i).1 h b
lemma tail_time (l : List (Step p)) (a : Step p) (i : Fin l.length) :
    (a::l).length-i.succ.val=l.length-i.val := by simp
lemma suffix {d : Input p} {l : List (Step p)} {a : Step p} {z : Oracle}
    (h : recurrence d (a::l) z) : recurrence d l z := by
  refine ⟨h.1,fun i h' b' => ?_⟩
  simpa only [tail_time,List.get_cons_succ] using h.2 i.succ h' b'
lemma bell_eq {d : Input p} (hd : (gold p).accepts d) (l : List (Step p)) (a : Step p)
    (z : Oracle) (hz : ∀ r b, z l.length r b = offline d (l.map Prod.fst) r b)
    (h b : ℕ) : bell d z (l.length+1) a.1 h b ↔ z (l.length+1) h b =
      offline d ((a::l).map Prod.fst) h b := by
  have dist (c : ℝ) :
      ∑ k, d.outcomeProb a.1 k * (d.reward a.1 k + c) =
      (∑ k, d.outcomeProb a.1 k * d.reward a.1 k) + c := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,(hd.2.2 a.1).2.2.2.1,one_mul]
  have mx (x y : ℝ) : max x y = max y x := max_comm _ _
  by_cases he : h=0 <;> by_cases be : b=0 <;>
    simp [bell,offline,dist,hz,he,be,Nat.pos_iff_ne_zero,max_comm]
lemma oracleValue {d : Input p} (hd : (gold p).accepts d) (l : List (Step p)) (z : Oracle)
    (hz : recurrence d l z) (h b : ℕ) : z l.length h b = offline d (l.map Prod.fst) h b := by
  induction l generalizing h b with
  | nil => exact hz.1 h b
  | cons a l ih =>
    exact (bell_eq hd l a z (ih (suffix hz)) h b).mp (hz.2 ⟨0,Nat.succ_pos _⟩ h b)
def oracle (d : Input p) (l : List (Step p)) : Oracle :=
  fun t h b => offline d ((l.drop (l.length-t)).map Prod.fst) h b
lemma oracleRec {d : Input p} (hd : (gold p).accepts d) (l : List (Step p)) :
    recurrence d l (oracle d l) := by
  have last (l : List (Step p)) (r b : ℕ) :
      oracle d l l.length r b = offline d (l.map Prod.fst) r b := by simp [oracle]
  have sameTail (l : List (Step p)) (a : Step p) (t : ℕ) (ht : t ≤ l.length) :
      oracle d (a::l) t = oracle d l t := by
    unfold oracle
    rw [show (a::l).length-t=l.length-t+1 by simp;omega]
    rfl
  constructor
  · intro h b
    simp [oracle,offline]
  · intro i h b
    induction l with
    | nil => exact Fin.elim0 i
    | cons a l ih =>
      cases i using Fin.cases with
      | zero =>
        have eq : ∀ r b, oracle d (a::l) l.length r b = offline d (l.map Prod.fst) r b := by
          rw [sameTail l a _ le_rfl]
          exact last _
        exact (bell_eq hd _ _ _ eq _ _).mpr (last _ _ _)
      | succ i =>
        rw [tail_time]
        simp only [bell,sameTail l a _ (Nat.sub_le _ _),sameTail l a _ (show l.length-i.val-1 ≤ l.length by omega)]
        exact ih i


def supported (d : Input p) (l : List (Step p)) :=
  ∀ z ∈ l, 0 < d.typeProb z.1 ∧ 0 < d.outcomeProb z.1 z.2
lemma money {d : Input p} {t h b : ℕ} {y : Volumes p} {u : Choices p} {z : Step p}
    (hy : solved d t h b y) (hc : localRule y u z)
    (ht : 1 ≤ t) (hj : 0 < d.typeProb z.1) (hk : 0 < d.outcomeProb z.1 z.2) :
    (yes u z → 0 < h) ∧ (u.first z.1 = .probe → 0 < b) := by
  have lp0 := hy.1
  have hi := lp0.1 z.1
  have hx : 0 < rank y z.1 (u.first z.1) := by
    have hp : 0 < forecast d t z.1 := mul_pos (Nat.cast_pos.mpr ht) hj
    have r0 : y.direct z.1 ≤ rank y z.1 (u.first z.1) := hc.1 .accept
    have r1 : y.probe z.1 ≤ rank y z.1 (u.first z.1) := hc.1 .probe
    have r2 : y.reject z.1 ≤ rank y z.1 (u.first z.1) := hc.1 .reject
    linarith [hi.2.2.2.1]
  have hn (j : Public p) : 0 ≤ ∑ k, y.hire j k :=
    Finset.sum_nonneg fun k _ => ((lp0.1 j).2.2.2.2 k).1
  have mh : y.direct z.1+(∑ k, y.hire z.1 k) ≤ (h:ℝ) :=
    (Finset.single_le_sum (f:=fun j => y.direct j+∑ k,y.hire j k)
      (fun j _ => add_nonneg (lp0.1 j).1 (hn j)) (Finset.mem_univ z.1)).trans lp0.2.1
  have mb : y.probe z.1 ≤ (b:ℝ) :=
    (Finset.single_le_sum (f:=y.probe) (fun j _ => (lp0.1 j).2.1)
      (Finset.mem_univ z.1)).trans lp0.2.2
  constructor
  · intro hu
    apply (Nat.cast_pos (α:=ℝ)).mp
    apply lt_of_lt_of_le _ mh
    rcases hu with ha|⟨ha,hp⟩
    · rw [ha] at hx
      exact add_pos_of_pos_of_nonneg hx (hn z.1)
    · rw [ha] at hx
      have hy' : y.decline z.1 z.2 ≤ y.hire z.1 z.2 := by
        simpa [hires,hp] using hc.2 ha
      have q : 0 < y.probe z.1 := hx
      have ht' := mul_pos hk q
      have hm : 0 < y.hire z.1 z.2 := by
        linarith [(hi.2.2.2.2 z.2).2.2]
      exact add_pos_of_nonneg_of_pos hi.1 (lt_of_lt_of_le hm (Finset.single_le_sum
        (f:=y.hire z.1) (fun k _ => (hi.2.2.2.2 k).1) (Finset.mem_univ _)))
  · intro ha
    rw [ha] at hx
    exact Nat.cast_pos.mp (lt_of_lt_of_le hx mb)

def track (d : Input p) (u : ChoicesAt p) (y : Allocation p) (l : List (Step p)) (h b : Book) :=
  ∀ i : Fin l.length, let t := l.length-i.val
                      let z := l.get i
                      solved d t (h t) (b t) (y t (h t) (b t)) ∧
                      localRule (y t (h t) (b t)) (u t (h t) (b t)) z ∧
                      budget h b t (u t (h t) (b t)) z
lemma trackCons {d : Input p} {u : ChoicesAt p} {y : Allocation p} {l : List (Step p)}
    {h b : Book} {a : Step p} (ht : track d u y (a::l) h b) :
    track d u y l h b := by
  intro i
  simpa only [tail_time,List.get_cons_succ] using ht i.succ

def setTop (h : Book) (n val : ℕ) : Book := fun t => if t=n then val else h t
lemma keep {n t : ℕ} (h : Book) (v : ℕ) (ht : t ≤ n) : setTop h (n+1) v t = h t :=
  if_neg (by omega)
lemma appendTrack {d : Input p} {u : ChoicesAt p} {y : Allocation p} {l : List (Step p)}
    {h b : Book} (ht : track d u y l h b) (H B : ℕ) :
    track d u y l (setTop h (l.length+1) H) (setTop b (l.length+1) B) := by
  intro i
  have h0 : l.length-i.val ≤ l.length := Nat.sub_le _ _
  have h1 : l.length-i.val-1 ≤ l.length := by omega
  dsimp only [budget]
  rw [keep _ _ h0,keep _ _ h0,keep _ _ h1,keep _ _ h1]
  exact ht i


lemma accounts {d : Input p} {x : Decision p} (hf : full d x) (l : List (Step p))
    (hs : supported d l) (ht : l.length ≤ d.realized.length) (H B : ℕ)
    (hh : H ≤ d.resource) (hb : B ≤ d.probes) :
    ∃ h b, h l.length = H ∧ b l.length = B ∧ track d x.policy x.solution l h b := by
  induction l generalizing H B with
  | nil => exact ⟨fun _ => H,fun _ => B,rfl,rfl,fun i => Fin.elim0 i⟩
  | cons a l ih =>
    let n := l.length+1
    obtain ⟨hy,hc⟩ := hf n H B (Nat.succ_pos _) ht hh hb
    obtain ⟨hj,hk⟩ := hs a (by simp)
    have hm := money hy (hc a) (Nat.succ_pos _) hj hk
    let h' := if yes (x.policy n H B) a then H-1 else H
    let b' := if (x.policy n H B).first a.1=.probe then B-1 else B
    have h0 : (h':ℝ) + (if yes (x.policy n H B) a then 1 else 0) = H := by
      by_cases e : yes (x.policy n H B) a
      · rw [if_pos e,show h'=H-1 from if_pos e,Nat.cast_sub (hm.1 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show h'=H from if_neg e,add_zero]
    have b0 : (b':ℝ) + (if (x.policy n H B).first a.1=.probe then 1 else 0) = B := by
      by_cases e : (x.policy n H B).first a.1=.probe
      · rw [if_pos e,show b'=B-1 from if_pos e,Nat.cast_sub (hm.2 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show b'=B from if_neg e,add_zero]
    obtain ⟨h,b,h1,b1,tr⟩ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      (by simp at ht; omega) h' b' (by dsimp only [h'];split <;> omega) (by dsimp only [b'];split <;> omega)
    let hh' := setTop h n H
    let bb' := setTop b n B
    have hu : hh' n=H := if_pos rfl
    have bu : bb' n=B := if_pos rfl
    refine ⟨hh',bb',hu,bu,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change solved d n (hh' n) (bb' n) (x.solution n (hh' n) (bb' n)) ∧
        localRule (x.solution n (hh' n) (bb' n)) (x.policy n (hh' n) (bb' n)) a ∧
        budget hh' bb' n (x.policy n (hh' n) (bb' n)) a
      have hu' : hh' (n-1)=h' := (keep h H (show l.length ≤ l.length from le_rfl)).trans h1
      have bu' : bb' (n-1)=b' := (keep b B (show l.length ≤ l.length from le_rfl)).trans b1
      rw [budget,hu,bu,hu',bu']
      exact ⟨hy,hc a,h0,b0⟩
    | succ i =>
      dsimp only
      rw [tail_time]
      exact appendTrack tr H B i

lemma totalCons (d : Input p) (u : ChoicesAt p) (a : Step p) (l : List (Step p)) (h b : Book) :
    total d u (a::l) h b =
      paid d (u (l.length+1) (h (l.length+1)) (b (l.length+1))) a + total d u l h b := by
  let f : Fin (l.length+1) → ℝ := fun i =>
    let t := (a::l).length-i.val
    paid d (u t (h t) (b t)) ((a::l).get i)
  refine (Fin.sum_univ_succ f).trans ?_
  refine congrArg₂ (·+·) rfl (Finset.sum_congr rfl ?_)
  intro i _
  dsimp only [f]
  rw [tail_time];rfl


def agreement (u v : ChoicesAt p) (h b : Book) (l : List (Step p)) :=
  ∀ i : Fin l.length, let t := l.length-i.val
                      same (u t (h t) (b t)) (v t (h t) (b t)) (l.get i)
lemma acts {d : Input p} (hd : (gold p).accepts d) (x : Plan p) (y : Allocation p)
    {h b : Book} (tr : track d x.policy y d.realized h b) :
    agreement x.policy (extend hd x y).policy h b d.realized := by
  intro i
  have g := tr i
  dsimp only [extend,solution]
  rw [if_pos g.1]
  exact stable g.2.1
lemma spend {r t : ℕ} {e : Prop} [Decidable e]
    (he : (r:ℝ)+(if e then 1 else 0) = t) :
    (e → t ≠ 0 ∧ t-1=r) ∧ (¬e → t=r) := by
  constructor
  · intro h
    rw [if_pos h] at he
    have ht : r+1=t := by exact_mod_cast he
    omega
  · intro h
    rw [if_neg h,add_zero] at he
    exact Nat.cast_injective (R:=ℝ) he.symm
lemma rollout {d : Input p} {u v : ChoicesAt p} {y : Allocation p}
    {l : List (Step p)} {h b : Book} (tr : track d u y l h b) (ag : agreement u v h b l) :
    run d v l (h l.length) (b l.length) = some (total d u l h b) := by
  induction l with
  | nil => simp [run,total]
  | cons a l ih =>
    have z : Fin (a::l).length := ⟨0,Nat.succ_pos _⟩
    have eq := ih (trackCons tr) (fun i => by
      simpa only [tail_time] using ag i.succ)
    let n := l.length+1
    let U := u n (h n) (b n)
    let V := v n (h n) (b n)
    have co : same U V a := ag ⟨0,Nat.succ_pos _⟩
    have bu : budget h b n U a := (tr ⟨0,Nat.succ_pos _⟩).2.2
    obtain ⟨hs,hr⟩ := spend bu.1
    obtain ⟨bs,br⟩ := spend bu.2
    rw [totalCons,run]
    dsimp only [List.length_cons]
    rw [←co.1]
    cases e : U.first a.1 with
    | accept =>
      have h1 := hs (Or.inl e)
      have b1 := br (by rw [e];simp)
      have ep : paid d U a = d.reward a.1 a.2 := if_pos (Or.inl e)
      rw [if_neg h1.1,ep,h1.2,b1,show n-1=l.length from rfl,eq];rfl
    | reject =>
      have h1 := hr (by simp [yes,e])
      have b1 := br (by simp [e])
      have ep : paid d U a = 0 := if_neg (by simp [yes,e])
      rw [ep,h1,b1,show n-1=l.length from rfl,eq,zero_add]
    | probe =>
      have b1 := bs e
      rw [if_neg b1.1,←co.2 e]
      by_cases ck : U.second a.1 a.2 = true
      · have h1 := hs (Or.inr ⟨e,ck⟩)
        have ep : paid d U a = d.reward a.1 a.2 := if_pos (Or.inr ⟨e,ck⟩)
        rw [if_pos ck,if_neg h1.1,ep,h1.2,b1.2,show n-1=l.length from rfl,eq,if_neg h1.1];rfl
      · have h1 := hr (by simp [yes,e,ck])
        have ep : paid d U a = 0 := if_neg (by simp [yes,e,ck])
        rw [if_neg ck,ep,h1,b1.2,show n-1=l.length from rfl,eq,zero_add]



def lpOpt (d : Input p) (h b : ℕ) (z : Public p → ℝ) : ℝ :=
  sSup {r | ∃ y, lp d h b z y ∧ score d y=r}
def conditional (d : Input p) (future : List (Public p)) (h b : ℕ)
    (j : Public p) (k : Outcome p) (a : First) :=
  let m := fun i => ((future.filter fun z => z=i).length : ℝ)
  let stay := lpOpt d h b m
  match a with
  | .accept => d.reward j k+stay
  | .reject => stay
  | .probe => if h>0 then max (d.reward j k+lpOpt d (h-1) b m) stay else stay
lemma half (d : Input p) : conditional d = halfValue d := by
  funext l h b j k a
  cases a <;> by_cases hh : h=0 <;>
    simp [conditional,halfValue,hh,max_comm,lpOpt,lpValue,lp_eq,score_eq,Nat.pos_iff_ne_zero]

theorem fromGold {d : Input p} (hd : (gold p).accepts d) (hs : supported d d.realized)
    (x : Decision p) (hx : (gold p).feasible d x) :
    ∃ (h b : Book) (z : Oracle),
      (submitted p).feasible d ((gold p).observe d x,x.solution,h,b,z) ∧
      (submitted p).value d ((gold p).observe d x,x.solution,h,b,z) = (gold p).value d x := by
  obtain ⟨hl,hf⟩ := (full_iff d x).mp hx
  obtain ⟨h,b,hh,hb,tr⟩ := accounts hf d.realized hs le_rfl d.resource d.probes le_rfl le_rfl
  have ag : agreement x.policy x.policy h b d.realized := fun _ => ⟨rfl,fun _ => rfl⟩
  have he := rollout tr ag
  rw [hh,hb] at he
  have o := oracleRec hd d.realized
  refine ⟨h,b,oracle d d.realized,(verbatim _ _).mpr ?_,score_eq d x.volume⟩
  exact ⟨hl,⟨hh,hb⟩,fun i => (tr i).1,fun i => (tr i).2.1.1,fun i => (tr i).2.1.2,
    fun i => (tr i).2.2,he,o.1,fun i H B => ⟨o.2 i H B,(oracleValue hd _ _ o _ _).symm⟩⟩

theorem toGold {d : Input p} (hd : (gold p).accepts d) (x : Plan p) (y : Allocation p)
    (h b : Book) (z : Oracle) (hx : (submitted p).feasible d (x,y,h,b,z)) :
    ∃ u : Decision p, (gold p).feasible d u ∧ u.volume = x.volume ∧
      (gold p).value d u = (submitted p).value d (x,y,h,b,z) ∧
      ((gold p).observe d u).collected = x.collected ∧
      ((gold p).observe d u).benchmark = x.benchmark ∧
      ((gold p).observe d u).conditionalRelaxation = conditional d ∧
      agreement x.policy u.policy h b d.realized ∧
      ∀ i : Fin d.realized.length, let t := d.realized.length-i.val
                                   u.solution t (h t) (b t)=y t (h t) (b t) := by
  obtain ⟨hl,⟨hh,hb⟩,sol,first,second,bu,col,bound,off⟩ := (verbatim _ _).mp hx
  have tr : track d x.policy y d.realized h b :=
    fun i => ⟨sol i,⟨first i,second i⟩,bu i⟩
  have ag := acts hd _ _ tr
  have hc := rollout tr ag
  dsimp only at hh hb
  rw [hh,hb] at hc
  have recu : recurrence d d.realized z := ⟨bound,fun i H B => (off i H B).1⟩
  have ho : x.benchmark = z d.realized.length d.resource d.probes := (off ⟨0,hd.1⟩ 0 0).2
  refine ⟨extend hd x y,(full_iff _ _).mpr ⟨hl,fullExtension hd x y⟩,rfl,
    (score_eq d x.volume).symm,hc.trans col.symm,?_,(half d).symm,ag,?_⟩
  · exact ((oracleValue hd _ _ recu _ _).symm.trans ho.symm)
  · intro i
    dsimp only [extend,solution]
    exact if_pos (sol i)

-- The primary planning objective does not require a realized sample.
-- This equivalence includes inputs whose optional test path is outside support.
theorem planning {d : Input p} (hd : (gold p).accepts d) (m : Volumes p) (v : ℝ) :
    (∃ x : Decision p, (gold p).feasible d x ∧ x.volume=m ∧ (gold p).value d x=v) ↔
    lp d d.resource d.probes d.arrivals m ∧ score d m=v := by
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨((full_iff d x).mp hx).1,score_eq d x.volume⟩
  · rintro ⟨hl,rfl⟩
    let x : Plan p := ⟨⟨m,fun _ _ _ => ⟨fun _ => .reject,fun _ _ => false⟩⟩,
      none,0,conditional d⟩
    let y : Allocation p := fun _ _ _ => m
    exact ⟨extend hd x y,(full_iff _ _).mpr ⟨hl,fullExtension hd x y⟩,rfl,(score_eq d m).symm⟩
end Probe
open Probe
theorem effective {p : GParam} (d : Input p) (hd : (gold p).accepts d) (hs : supported d d.realized)
    (m : Volumes p) (r : Option ℝ) (q v : ℝ) :
    (∃ x : Decision p, (gold p).feasible d x ∧ x.volume=m ∧
      ((gold p).observe d x).collected=r ∧ ((gold p).observe d x).benchmark=q ∧ (gold p).value d x=v) ↔
    ∃ a : Data p, (submitted p).feasible d a ∧ a.1.volume=m ∧
      a.1.collected=r ∧ a.1.benchmark=q ∧ (submitted p).value d a=v := by
  constructor
  · rintro ⟨x,hx,rfl,rfl,rfl,rfl⟩
    obtain ⟨h,b,z,hz,hv⟩ := fromGold hd hs x hx
    exact ⟨_,hz,rfl,rfl,rfl,hv⟩
  · rintro ⟨⟨x,y,h,b,z⟩,hx,rfl,rfl,rfl,rfl⟩
    obtain ⟨u,hu,h1,h2,h3,h4,_⟩ := toGold hd x y h b z hx
    exact ⟨u,hu,h1,h3,h4,h2⟩
end
#print axioms Probe.half
#print axioms Probe.planning
#print axioms Probe.toGold
#print axioms Probe.fromGold
#print axioms effective

#check effective

#check Probe.half
#check Probe.planning
#check Probe.toGold
#check Probe.fromGold
#check effective

-- status: values
-- scope: 全输入、每个规划量的目标值集一致。零质量事件在并列时选拒绝，避免透支。未宣称所有离轨策略或辅助输出逐项相同。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Probe Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam}
def fallback : Choices p := ⟨fun _ => .reject,fun _ _ => false⟩
lemma safeMoney {d : Input p} {t h b : ℕ} {y : Volumes p} {u : Choices p} {z : Step p}
    (hy : solved d t h b y) (hu : u = complete y fallback) :
    (yes u z → 0 < h) ∧ (u.first z.1 = .probe → 0 < b) := by
  have hi := hy.1.1 z.1
  have hn (j : Public p) : 0 ≤ ∑ k, y.hire j k :=
    Finset.sum_nonneg fun k _ => ((hy.1.1 j).2.2.2.2 k).1
  have mh : y.direct z.1+(∑ k, y.hire z.1 k) ≤ (h:ℝ) :=
    (Finset.single_le_sum (f:=fun j => y.direct j+∑ k,y.hire j k)
      (fun j _ => add_nonneg (hy.1.1 j).1 (hn j)) (Finset.mem_univ z.1)).trans hy.1.2.1
  have mb : y.probe z.1 ≤ (b:ℝ) :=
    (Finset.single_le_sum (f:=y.probe) (fun j _ => (hy.1.1 j).2.1)
      (Finset.mem_univ z.1)).trans hy.1.2.2
  have pos (e : u.first z.1 ≠ .reject) : 0 < Probe.rank y z.1 (u.first z.1) := by
    by_contra! bad
    have a := (completes y fallback z).1
    rw [← hu] at a
    have win : wins y z.1 .reject := fun v => (a v).trans (bad.trans hi.2.2.1)
    exact e (hu ▸ show (complete y fallback).first z.1 = .reject from if_pos win)
  constructor
  · intro hv
    apply (Nat.cast_pos (α:=ℝ)).mp
    apply lt_of_lt_of_le _ mh
    rcases hv with ha|⟨ha,hp⟩
    · have t := pos (by simp [ha])
      rw [ha] at t
      exact add_pos_of_pos_of_nonneg t (hn z.1)
    · have hh : 0 < y.hire z.1 z.2 := by
        by_contra! bad
        have a : hires y z false := bad.trans (hi.2.2.2.2 z.2).2.1
        rw [hu] at hp
        have ab : (complete y fallback).second z.1 z.2 = false := if_pos a
        simp [ab] at hp
      exact add_pos_of_nonneg_of_pos hi.1 (lt_of_lt_of_le hh (Finset.single_le_sum
        (f:=y.hire z.1) (fun k _ => (hi.2.2.2.2 k).1) (Finset.mem_univ _)))
  · intro ha
    have t := pos (by simp [ha])
    rw [ha] at t
    exact Nat.cast_pos.mp (lt_of_lt_of_le t mb)
lemma safeAccounts {d : Input p} {x : Decision p} (hf : full d x) (l : List (Step p))
    (safe : ∀ t h b, x.policy t h b = complete (x.solution t h b) fallback) (ht : l.length ≤ d.realized.length) (H B : ℕ)
    (hh : H ≤ d.resource) (hb : B ≤ d.probes) :
    ∃ h b, h l.length = H ∧ b l.length = B ∧ track d x.policy x.solution l h b := by
  induction l generalizing H B with
  | nil => exact ⟨fun _ => H,fun _ => B,rfl,rfl,fun i => Fin.elim0 i⟩
  | cons a l ih =>
    let n := l.length+1
    obtain ⟨hy,hc⟩ := hf n H B (Nat.succ_pos _) ht hh hb
    have hm := safeMoney (u:=x.policy n H B) (z:=a) hy (safe n H B)
    let h' := if yes (x.policy n H B) a then H-1 else H
    let b' := if (x.policy n H B).first a.1=.probe then B-1 else B
    have h0 : (h':ℝ) + (if yes (x.policy n H B) a then 1 else 0) = H := by
      by_cases e : yes (x.policy n H B) a
      · rw [if_pos e,show h'=H-1 from if_pos e,Nat.cast_sub (hm.1 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show h'=H from if_neg e,add_zero]
    have b0 : (b':ℝ) + (if (x.policy n H B).first a.1=.probe then 1 else 0) = B := by
      by_cases e : (x.policy n H B).first a.1=.probe
      · rw [if_pos e,show b'=B-1 from if_pos e,Nat.cast_sub (hm.2 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show b'=B from if_neg e,add_zero]
    obtain ⟨h,b,h1,b1,tr⟩ := ih
      (by simp at ht; omega) h' b' (by dsimp only [h'];split <;> omega) (by dsimp only [b'];split <;> omega)
    let hh' := setTop h n H
    let bb' := setTop b n B
    have hu : hh' n=H := if_pos rfl
    have bu : bb' n=B := if_pos rfl
    refine ⟨hh',bb',hu,bu,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change solved d n (hh' n) (bb' n) (x.solution n (hh' n) (bb' n)) ∧
        localRule (x.solution n (hh' n) (bb' n)) (x.policy n (hh' n) (bb' n)) a ∧
        budget hh' bb' n (x.policy n (hh' n) (bb' n)) a
      have hu' : hh' (n-1)=h' := (keep h H (show l.length ≤ l.length from le_rfl)).trans h1
      have bu' : bb' (n-1)=b' := (keep b B (show l.length ≤ l.length from le_rfl)).trans b1
      rw [budget,hu,bu,hu',bu']
      exact ⟨hy,hc a,h0,b0⟩
    | succ i =>
      dsimp only
      rw [tail_time]
      exact appendTrack tr H B i

theorem R14 : ∀ p : GParam, (model p).sense = (submitted p).sense ∧
    ∀ d : Input p,(model p).accepts d → ∀ (m : Volumes p) (v : ℝ),
    (∃ x : Decision p, (model p).feasible d x ∧ x.volume=m ∧ (model p).value d x=v) ↔
    ∃ a : Data p,(submitted p).feasible d a ∧ a.1.volume=m ∧ (submitted p).value d a=v := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd m v
  constructor
  · intro h
    obtain ⟨hl,hv⟩ := (Probe.planning hd m v).mp h
    let base : Plan p := ⟨⟨m,fun _ _ _ => fallback⟩,none,0,conditional d⟩
    let init : Allocation p := fun _ _ _ => m
    let x := extend hd base init
    have hf : full d x := fullExtension hd _ _
    obtain ⟨h,b,hh,hb,tr⟩ := safeAccounts hf d.realized (fun _ _ _ => rfl) le_rfl d.resource d.probes le_rfl le_rfl
    have ag : agreement x.policy x.policy h b d.realized := fun _ => ⟨rfl,fun _ => rfl⟩
    have he := rollout tr ag
    rw [hh,hb] at he
    have o := oracleRec hd d.realized
    refine ⟨((gold p).observe d x,x.solution,h,b,oracle d d.realized),(verbatim _ _).mpr ?_,rfl,hv⟩
    exact ⟨hl,⟨hh,hb⟩,fun i => (tr i).1,fun i => (tr i).2.1.1,fun i => (tr i).2.1.2,
      fun i => (tr i).2.2,he,o.1,fun i H B => ⟨o.2 i H B,(oracleValue hd _ _ o _ _).symm⟩⟩
  · rintro ⟨⟨x,y,h,b,z⟩,hx,rfl,rfl⟩
    obtain ⟨u,hu,h1,h2,_⟩ := toGold hd x y h b z hx
    exact ⟨u,hu,h1,h2⟩
end
#print axioms R14
#check R14

-- first, second, bounds, transition, report. An arbitrary observed maximizer,
-- including a tie, can be extended to all reveals of that stage. Only the
-- public type is used for the first action. No hidden subtype peek.
namespace Continuation
open WholeReference Probe Classical
open scoped BigOperators
noncomputable section
variable {p : GParam}
def safe (u : Choices p) (z : Step p) (h b : ℕ) :=
    (yes u z → 0 < h) ∧ (u.first z.1 = .probe → 0 < b)
def patch (y : Volumes p) (u : Choices p) (z : Step p) : Choices p :=
  ⟨fun j => if j=z.1 then u.first j else (complete y fallback).first j,
   fun j k => if (j,k)=z then u.second j k else (complete y fallback).second j k⟩
theorem allSecond (y : Volumes p) (z : Step p) :
    hires y z ((complete y fallback).second z.1 z.2) := by
  dsimp only [complete]
  split
  · assumption
  · rename_i bad
    simp [fallback,hires] at bad ⊢
    exact bad.le
theorem safeSecond {d : Input p} {t h b : ℕ} {y : Volumes p} (z : Step p)
    (hy : solved d t h b y) (hs : (complete y fallback).second z.1 z.2=true) :
    0 < h := by
  have hi := hy.1.1 z.1
  have hn (j : Public p) : 0 ≤ ∑ k, y.hire j k :=
    Finset.sum_nonneg fun k _ => ((hy.1.1 j).2.2.2.2 k).1
  have mh : y.direct z.1+(∑ k, y.hire z.1 k) ≤ (h:ℝ) :=
    (Finset.single_le_sum (f:=fun j => y.direct j+∑ k,y.hire j k)
      (fun j _ => add_nonneg (hy.1.1 j).1 (hn j)) (Finset.mem_univ z.1)).trans hy.1.2.1
  have pos : 0 < y.hire z.1 z.2 := by
    by_contra! bad
    have a : hires y z false := bad.trans (hi.2.2.2.2 z.2).2.1
    have ab : (complete y fallback).second z.1 z.2 = false := if_pos a
    simp [ab] at hs
  exact Nat.cast_pos.mp (lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos hi.1 (lt_of_lt_of_le pos (Finset.single_le_sum
      (f:=y.hire z.1) (fun k _ => (hi.2.2.2.2 k).1) (Finset.mem_univ _)))) mh)
theorem offPath {d : Input p} {t h b : ℕ} {y : Volumes p} {u : Choices p} {z : Step p}
    (hy : solved d t h b y) (localStep : localRule y u z) (hs : safe u z h b) :
    same u (patch y u z) z ∧ paid d u z=paid d (patch y u z) z ∧
    ∀ w, localRule y (patch y u z) w ∧ safe (patch y u z) w h b := by
  refine ⟨by simp [same,patch],by simp [paid,yes,patch],?_⟩
  intro w
  by_cases e : w=z
  · subst w
    simpa [localRule,safe,yes,patch] using And.intro localStep hs
  have second : (patch y u z).second w.1 w.2 = (complete y fallback).second w.1 w.2 := if_neg e
  have first : wins y w.1 ((patch y u z).first w.1) := by
    dsimp only [patch]
    split
    · rename_i ef
      rw [ef]
      exact localStep.1
    · exact (completes y fallback w).1
  refine ⟨⟨first,fun _ => by rw [second];exact allSecond _ _⟩,?_,?_⟩
  · rintro (acc|⟨_,yes'⟩)
    · by_cases ef : w.1=z.1
      · simp only [patch,ef,if_true] at acc
        exact hs.1 (Or.inl acc)
      · have a : (complete y fallback).first w.1 = .accept := by simpa [patch,ef] using acc
        exact (safeMoney (z:=w) hy rfl).1 (Or.inl a)
    · rw [second] at yes'
      exact safeSecond w hy yes'
  · intro probe
    by_cases ef : w.1=z.1
    · simp only [patch,ef,if_true] at probe
      exact hs.2 probe
    · have a : (complete y fallback).first w.1 = .probe := by simpa [patch,ef] using probe
      exact (safeMoney (z:=w) hy rfl).2 a
#print axioms offPath
end
end Continuation

namespace WholePolicy
noncomputable section
open Classical WholeReference Probe Continuation
variable {p : GParam}
theorem expandAll (d : Input p) (hd : (gold p).accepts d) (u : ChoicesAt p) (y : Allocation p)
    (l : List (Step p)) (h b : Book) (tr : track d u y l h b) :
    ∃ v : ChoicesAt p, (∀ t H B, solved d t H B (solution hd y t H B) ∧
      ∀ w, localRule (solution hd y t H B) (v t H B) w ∧ safe (v t H B) w H B) ∧
      agreement u v h b l ∧ run d v l (h l.length) (b l.length) = some (total d u l h b) := by
  have ex (t H B : ℕ) : ∃ c : Choices p,
      (solved d t H B (solution hd y t H B) ∧
        ∀ w, localRule (solution hd y t H B) c w ∧ safe c w H B) ∧
      ∀ i : Fin l.length, l.length-i.val=t → h t=H → b t=B → same (u t H B) c (l.get i) := by
    by_cases here : ∃ i : Fin l.length, l.length-i.val=t ∧ h t=H ∧ b t=B
    · obtain ⟨i,rfl,rfl,rfl⟩ := here
      obtain ⟨best,f,z⟩ := tr i
      have ok : safe (u (l.length-i.val) (h (l.length-i.val)) (b (l.length-i.val))) (l.get i)
          (h (l.length-i.val)) (b (l.length-i.val)) :=
        ⟨fun a => Nat.pos_of_ne_zero ((spend z.1).1 a).1,fun a => Nat.pos_of_ne_zero ((spend z.2).1 a).1⟩
      have eq : solution hd y (l.length-i.val) (h (l.length-i.val)) (b (l.length-i.val)) =
          y (l.length-i.val) (h (l.length-i.val)) (b (l.length-i.val)) := if_pos best
      obtain ⟨agree,_,all⟩ := offPath best f ok
      rw [eq]
      refine ⟨_,⟨best,all⟩,?_⟩
      intro j ej _ _
      have ji : j=i := Fin.ext (by omega)
      rw [ji]
      exact agree
    · have opt : solved d t H B (solution hd y t H B) := by
        unfold solution
        split
        · assumption
        · exact (optimal hd _ _ _).choose_spec
      refine ⟨complete _ fallback,⟨opt, fun w => ⟨completes _ _ w,safeMoney opt rfl⟩⟩,?_⟩
      exact fun i e f g => False.elim (here ⟨i,e,f,g⟩)
  let v : ChoicesAt p := fun t H B => (ex t H B).choose
  have eq : agreement u v h b l := fun i => (ex _ _ _).choose_spec.2 i rfl rfl rfl
  exact ⟨v,fun t H B => (ex t H B).choose_spec.1,eq,rollout tr eq⟩
#print axioms expandAll
end
end WholePolicy
namespace ArrivalLaw
noncomputable section
open WholeReference Probe
open scoped BigOperators
variable {p : GParam} {T : ℕ}
abbrev Arrivals (p : GParam) (T : ℕ) := Fin T → Public p
abbrev Reveals (p : GParam) (T : ℕ) := Fin T → Outcome p
structure Joint (d : Input p) (T : ℕ) where
  μ : Arrivals p T → ℝ
  pos : ∀ x, 0≤μ x
  prob : (∑ x, μ x)=1
  marginal : ∀ (t : Fin T) (j : Public p), (∑ x, if x t=j then μ x else 0)=d.typeProb j
def valid (d : Input p) :=
  (∑ j, d.typeProb j)=1 ∧ (∀ j, 0≤d.typeProb j ∧ 0<d.reward j (Fin.last p.extraOutcomes) ∧
    StrictMono (d.reward j) ∧ (∑ k, d.outcomeProb j k)=1 ∧ ∀ k, 0≤d.outcomeProb j k)
def pathProb (d : Input p) (J : Joint d T) (x : Arrivals p T) (z : Reveals p T) :=
  J.μ x * ∏ s, d.outcomeProb (x s) (z s)
def sameOnline (t : Fin T) (x y : Arrivals p T) (l k : Reveals p T) :=
  ∀ i, t≤i → x i=y i ∧ (t<i → l i=k i)
def advance (t : Fin T) (x y : Arrivals p T) (l k : Reveals p T) :=
  sameOnline t x y l k ∧ x=y
def realizedCount (A : Finset (Fin T)) (i : Arrivals p T) (j : Public p) :=
  ∑ t ∈ A, if i t=j then (1:ℝ) else 0
theorem predicted (d : Input p) (J : Joint d T) (A : Finset (Fin T)) (j : Public p) :
    (∑ i, J.μ i*realizedCount A i j)=forecast d A.card j := by
  simp only [realizedCount,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  simp [J.marginal,forecast]
theorem informed (t : Fin T) (x y : Arrivals p T) (l k : Reveals p T)
    (h : advance t x y l k) (A : Finset (Fin T)) :
    (∀ j, realizedCount A x j=realizedCount A y j) ∧ (∀ i, t<i → l i=k i) := by
  exact ⟨fun j => by rw [h.2], fun i e => (h.1 i e.le).2 e⟩
#print axioms predicted
#print axioms informed
end
end ArrivalLaw

namespace WholePolicy
open WholeReference Probe Continuation Classical
noncomputable section
variable {p : GParam}
def goodPublic (y : Volumes p) (u : Choices p) (h b : ℕ) (j : Public p) :=
  wins y j (u.first j) ∧ (u.first j=.accept → 0<h) ∧ (u.first j=.probe → 0<b)
def goodReveal (y : Volumes p) (u : Choices p) (h : ℕ) (z : Step p) :=
  hires y z (u.second z.1 z.2) ∧ (u.second z.1 z.2=true → 0<h)
def combine (y : Volumes p) (u : Choices p) (h b : ℕ) : Choices p where
  first := fun j => if goodPublic y u h b j then u.first j else (complete y fallback).first j
  second := fun j k => if goodReveal y u h (j,k) then u.second j k else (complete y fallback).second j k
theorem combined {d : Input p} {t h b : ℕ} {y : Volumes p} (u : Choices p)
    (hy : solved d t h b y) (z : Step p) :
    localRule y (combine y u h b) z ∧ safe (combine y u h b) z h b ∧
    (localRule y u z → safe u z h b → same u (combine y u h b) z) := by
  have a : goodPublic y (combine y u h b) h b z.1 := by
    unfold goodPublic
    dsimp only [combine]
    split
    · assumption
    · exact ⟨(completes y fallback z).1,fun e => (safeMoney (z:=z) hy rfl).1 (Or.inl e),
        (safeMoney (z:=z) hy rfl).2⟩
  have e : goodReveal y (combine y u h b) h z := by
    unfold goodReveal
    dsimp only [combine]
    split
    · assumption
    · exact ⟨allSecond y z,safeSecond z hy⟩
  refine ⟨⟨a.1,fun _ => e.1⟩,⟨?_,a.2.2⟩,?_⟩
  · rintro (yes|⟨_,yes⟩)
    · exact a.2.1 yes
    · exact e.2 yes
  · intro loc sa
    have g : goodPublic y u h b z.1 := ⟨loc.1,fun r => sa.1 (Or.inl r),sa.2⟩
    refine ⟨(if_pos g).symm,?_⟩
    intro q
    have r : goodReveal y u h z := ⟨loc.2 q,fun f => sa.1 (Or.inr ⟨q,f⟩)⟩
    exact (if_pos r).symm
theorem oneOnlinePolicy (d : Input p) (hd : (gold p).accepts d)
    (u : ChoicesAt p) (y : Allocation p) :
    ∃ v : ChoicesAt p, (∀ t H B, solved d t H B (solution hd y t H B) ∧
      ∀ w, localRule (solution hd y t H B) (v t H B) w ∧ safe (v t H B) w H B) ∧
      ∀ (l : List (Step p)) (h b : Book), track d u y l h b →
        agreement u v h b l ∧ run d v l (h l.length) (b l.length) = some (total d u l h b) := by
  let v : ChoicesAt p := fun t H B => combine (solution hd y t H B) (u t H B) H B
  refine ⟨v,?_,?_⟩
  · intro t H B
    have opt : solved d t H B (solution hd y t H B) := by
      unfold solution
      split
      · assumption
      · exact (optimal hd _ _ _).choose_spec
    exact ⟨opt,fun w => ⟨(combined _ opt w).1,(combined _ opt w).2.1⟩⟩
  intro l h b tr
  have ag : agreement u v h b l := by
    intro i
    obtain ⟨best,loc,z⟩ := tr i
    dsimp only [v,solution]
    rw [if_pos best]
    exact (combined _ best _).2.2 loc
      ⟨fun a => Nat.pos_of_ne_zero ((spend z.1).1 a).1,
       fun a => Nat.pos_of_ne_zero ((spend z.2).1 a).1⟩
  exact ⟨ag,rollout tr ag⟩
#print axioms combined
#print axioms oneOnlinePolicy
end
end WholePolicy


namespace ArrivalLaw
open WholeReference Probe
noncomputable section
variable {p : GParam} {T : ℕ}
-- Preserve all positive-probability atom payoffs in a correlated arrival law;
-- changes of ties on paths with zero probability never enter the comparison.
theorem expectedExecution (d : Input p) (hd : (gold p).accepts d)
    (J : Joint d T) (u : ChoicesAt p) (y : Allocation p)
    (l : Arrivals p T → Reveals p T → List (Step p))
    (h b : Arrivals p T → Reveals p T → Book)
    (tr : ∀ i z, 0 < pathProb d J i z → track d u y (l i z) (h i z) (b i z)) :
    ∃ v : ChoicesAt p,
      (∀ t H B, solved d t H B (solution hd y t H B) ∧ ∀ w,
          localRule (solution hd y t H B) (v t H B) w ∧ Continuation.safe (v t H B) w H B) ∧
      ∀ test : ℝ → ℝ,
        (∑ i, ∑ z, pathProb d J i z * test
          ((run d v (l i z) (h i z (l i z).length) (b i z (l i z).length)).getD 0)) =
        ∑ i, ∑ z, pathProb d J i z * test (total d u (l i z) (h i z) (b i z)) := by
  obtain ⟨v,hv,agree⟩ := WholePolicy.oneOnlinePolicy d hd u y
  refine ⟨v,hv,?_⟩
  intro test
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro z _
  have nonneg : 0 ≤ pathProb d J i z :=
    mul_nonneg (J.pos i) (Finset.prod_nonneg (fun t _ => (hd.2.2 (i t)).2.2.1 (z t)))
  rcases nonneg.eq_or_lt with e|pos
  · rw [←e,zero_mul,zero_mul]
  · rw [(agree _ _ _ (tr i z pos)).2]
    rfl
-- Bellman diagnostics, separate from the feasible region of (7).
-- Analyse the printed two-subtype LP over the entire optimal face.
def summary (a p r ha hr la lr : ℝ) :=
  0 ≤ a ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ ha ∧ 0 ≤ hr ∧ 0 ≤ la ∧ 0 ≤ lr ∧
  a+p+r=2 ∧ a+ha+la≤1 ∧ p≤2 ∧ ha+hr=p/10 ∧ la+lr=9*p/10
theorem allTies :
    summary 0 2 0 (1/5) 0 0 (9/5) ∧
    ∀ a p r ha hr la lr, summary a p r ha hr la lr →
      ha-la-4*a/5≤1/5 ∧
      (1/5≤ha-la-4*a/5 → p=2 ∧ a=0 ∧ r=0 ∧ ha=1/5 ∧ hr=0 ∧ la=0 ∧ lr=9/5) := by
  refine ⟨by norm_num [summary],?_⟩
  rintro a p r ha hr la lr ⟨A,P,R,H,G,L,K,E,B,D,C,F⟩
  refine ⟨by linarith,?_⟩
  intro top
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
def outside (high : Bool) :=
  ∃ a p r ha hr la lr, summary a p r ha hr la lr ∧ 1/5≤ha-la-4*a/5 ∧
    (1≤a ∨ 1≤r ∨ (1≤p ∧ if high then 1≤ha ∨ 1≤hr else 1≤la ∨ 1≤lr))
theorem diagnosticSplit : outside false ∧ ¬outside true ∧
    (1/5:ℝ)-max (1/10) (max (-(4/5)) (9/10*(1/10)+1/10*1))=1/100 := by
  refine ⟨⟨0,2,0,1/5,0,0,9/5,allTies.1,by norm_num,by norm_num⟩,?_,by norm_num⟩
  rintro ⟨a,p,r,ha,hr,la,lr,h,e,v⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := (allTies.2 _ _ _ _ _ _ _ h).2 e
  norm_num at v
#print axioms expectedExecution
#print axioms allTies
#print axioms diagnosticSplit
end
end ArrivalLaw
