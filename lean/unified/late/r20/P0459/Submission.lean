import InputContract
open WholeReference MeasureTheory Classical
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
namespace Manuscript
-- Policy over states, not the unobserved arrival sample.
def qualifies {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) (k : Nat) :=
  let z := trace d π ω k
  let s := z.state
  let a := π k s
  let work := s.pending ∪ (a.accept : Set p.Location)
  let forbidden := if d.subtractOnlyNew then s.pending ∪ ((a.accept : Set p.Location) \ {s.pos})
                   else work \ {s.pos}
  let u := (trace d π ω (k+1)).state
  0 ≤ s.time ∧ s.time ≤ d.duration ∧ (a.accept : Set p.Location) ⊆ s.batch ∧
  (a.dest ∈ work ∨ a.dest = s.pos ∨ a.dest = d.depot) ∧
  (a.dest = d.depot → forbidden = ∅) ∧
  route d s.pos work (d.duration - s.time - (if a.dest = s.pos then d.waitTime else 0)) ∧
  (d.mode = .general → a.dest = s.pos → s.pending = work) ∧
  (z.terminal = true → s.pos = d.depot ∧ s.pending = ∅ ∧ s.batch = ∅) ∧
  (z.terminal = false → s.time ≤ u.time ∧ u.time ≤ d.duration ∧
    (a.dest = s.pos → u.pending ⊆ work ∧ work \ u.pending ⊆ {s.pos}) ∧
    (∀ i j v t r, d.calls ω i = some (t,v) → d.calls ω j = some (r,v) →
      s.time < t → t ≤ u.time → s.time < r → r ≤ u.time → v ∈ u.batch → i = j))
def revenue {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) : ℝ≥0∞ :=
  ∑' k : Nat, if active d π ω k then
    ((π k (trace d π ω k).state).accept.card : ℝ≥0∞) else 0
end Manuscript
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d π =>
    (∀ k, @Measurable (State p) (Action p) d.stateSpace d.actionSpace (π k)) ∧
    (∀ ω k, active d π ω k → Manuscript.qualifies d π ω k) ∧
    (∀ᵐ ω ∂d.law, ∃ k : Nat, (trace d π ω k).terminal = true) ∧ Measurable (Manuscript.revenue d π)
  observe := fun _ π => π
  value := fun d π => ∫⁻ ω, Manuscript.revenue d π ω ∂d.law
  sense := .max
end
