import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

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
