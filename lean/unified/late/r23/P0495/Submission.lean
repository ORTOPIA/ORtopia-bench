import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
namespace Candidate
open TransitReplay
def mandatory {p : WholeReference.Parameter} (d : TransitReplay.Input p) (w : World p) : Prop :=
  (∀ q ∈ d.requests, ∃ t, (q.root,t) ∈ w.completions) ∧
  (∀ v ∈ d.cars, ∀ l ∈ v.legs, ∃ t, (l.request.root,t) ∈ w.completions) ∧
  ∀ a ∈ w.choices, a.2.2.mode = .both →
    ∃ b ∈ w.choices, b.2.1 = a.2.1+1 ∧ b.2.2.mode = .direct ∧
      ∃ leg ∈ w.visits, leg.id = b.2.1 ∧ leg.pick = false ∧
        (a.2.1/2,leg.time) ∈ w.completions
def settings (gamma beta : ℝ) : Prop := 0 ≤ gamma ∧ gamma ≤ 1 ∧ beta ≠ 0
def replay {p : WholeReference.Parameter} (d : TransitReplay.Input p) (negative positive : Bool)
    (w : World p) : List (World p) → Prop
  | [] => w.halt.isNone ∧ nextEvent d w = none ∧ mandatory d w
  | v::vs => step d negative positive w v ∧ replay d negative positive v vs
end Candidate
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) Unit where
  Raw := fun _ => Plan p
  accepts := fun d => Candidate.settings d.gamma d.beta
  feasible := fun d x => ∀ a b, Candidate.replay d a b (TransitReplay.initial d) (x a b)
  observe := fun _ x => x
  value := fun _ _ => ()
  sense := .min
end
