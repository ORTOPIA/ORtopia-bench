import SelectedModel
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace WholeReference
open MeasureTheory Classical
open scoped BigOperators ENNReal
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

-- The historical finite integer branch remains available as WaitAndRouting.model.
-- These type parameters impose no cardinality restriction on locations, IDs or draws.
structure Parameter where
  Location : Type
  Sample : Type
  Request : Type
  sampleSpace : MeasurableSpace Sample
instance (p : Parameter) : MeasurableSpace p.Sample := p.sampleSpace
structure State (p : Parameter) where
  pos : p.Location
  time : ℝ
  pending : Set p.Location
  batch : Set p.Location
structure Action (p : Parameter) where
  accept : Finset p.Location
  dest : p.Location
abbrev Past (p : Parameter) := List (State p × Action p)
inductive Mode where | general | publicData | custom
  deriving DecidableEq
abbrev Plan (p : Parameter) := Nat → State p → Action p
abbrev Value (_ : Parameter) := ℝ≥0∞
structure Input (p : Parameter) where
  depot : p.Location
  early : Set p.Location
  duration : ℝ
  waitTime : ℝ
  drive : p.Location → p.Location → ℝ
  law : Measure p.Sample
  calls : p.Sample → p.Request → Option (ℝ × p.Location)
  stateSpace : MeasurableSpace (State p)
  actionSpace : MeasurableSpace (Action p)
  -- Both mechanisms receive only already observed history and the current record.
  waiting : Past p → State p → Action p → Set p.Location
  stop : Past p → State p → Bool
  mode : Mode
  subtractOnlyNew : Bool

def batch {p : Parameter} (d : Input p) (ω : p.Sample) (l r : ℝ) : Set p.Location :=
  {v | ∃ id t, d.calls ω id = some (t,v) ∧ l < t ∧ t ≤ r}
def route {p : Parameter} (d : Input p) (u : p.Location) (jobs : Set p.Location) (budget : ℝ) : Prop :=
  ∃ (n : Nat) (v : Fin (n+1) → p.Location), v 0 = u ∧ v (Fin.last n) = d.depot ∧
     jobs ⊆ Set.range v ∧ (∑ i : Fin n, d.drive (v i.castSucc) (v i.succ)) ≤ budget
def initial {p : Parameter} (d : Input p) : State p := ⟨d.depot, 0, d.early, ∅⟩
def post {p : Parameter} (s : State p) (a : Action p) := s.pending ∪ (a.accept : Set p.Location)
def allowed {p : Parameter} (d : Input p) (s : State p) (a : Action p) : Prop :=
  let jobs := post s a
  let remaining := if d.subtractOnlyNew then s.pending ∪ ((a.accept : Set p.Location) \ {s.pos})
                   else jobs \ {s.pos}
  (a.accept : Set p.Location) ⊆ s.batch ∧
  (a.dest ∈ jobs ∨ a.dest = s.pos ∨ a.dest = d.depot) ∧
  (a.dest = d.depot → remaining = ∅) ∧
  route d s.pos jobs (d.duration - s.time - (if a.dest = s.pos then d.waitTime else 0)) ∧
  (d.mode = .general → a.dest = s.pos → s.pending = jobs)

structure Record (p : Parameter) where
  past : Past p
  state : State p
  terminal : Bool
def beginDay {p : Parameter} (d : Input p) : Record p :=
  ⟨[],initial d,if d.mode = .general then d.stop [] (initial d) else false⟩
def nextTime {p : Parameter} (d : Input p) (s : State p) (a : Action p) :=
  s.time + if a.dest = s.pos then d.waitTime else d.drive s.pos a.dest
def advance {p : Parameter} (d : Input p) (ω : p.Sample) (z : Record p) (a : Action p) : Record p :=
  let s := z.state
  let finish := nextTime d s a
  let left := if a.dest = s.pos then
                (if d.mode = .general then d.waiting z.past s a else post s a)
              else post s a \ {s.pos}
  let hist := z.past ++ [(s,a)]
  let next : State p := ⟨a.dest,finish,left,batch d ω s.time finish⟩
  let forced := decide (a.dest = d.depot ∧ left = ∅ ∧
    (s.pos ≠ d.depot ∨ (d.mode = .custom ∧ finish = d.duration)))
  let done := if d.mode = .general then d.stop hist next else forced
  ⟨hist,if done = true ∧ d.mode ≠ .general then {next with batch := ∅} else next,done⟩

def trace {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) : Nat → Record p
  | 0 => beginDay d
  | n+1 => let z := trace d π ω n
           if z.terminal then z else advance d ω z (π n z.state)
def active {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) (k : Nat) : Prop :=
  ∀ j, j < k → (trace d π ω j).terminal = false
def stepValid {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) (k : Nat) : Prop :=
  let z := trace d π ω k
  let s := z.state
  let a := π k s
  let nxt := (advance d ω z a).state
  0 ≤ s.time ∧ s.time ≤ d.duration ∧ allowed d s a ∧
  (z.terminal = true → s.pos = d.depot ∧ s.pending = ∅ ∧ s.batch = ∅) ∧
  (z.terminal = false →
    s.time ≤ nxt.time ∧ nxt.time ≤ d.duration ∧
    (a.dest = s.pos → nxt.pending ⊆ post s a ∧ post s a \ nxt.pending ⊆ {s.pos}) ∧
    (∀ i j v t u, d.calls ω i = some (t,v) → d.calls ω j = some (u,v) →
      s.time < t → t ≤ nxt.time → s.time < u → u ≤ nxt.time → v ∈ nxt.batch → i = j))

-- Sum through the terminal decision, with no artificial truncation index.
def gain {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) : ℝ≥0∞ :=
  ∑' k : Nat, if active d π ω k then ((π k (trace d π ω k).state).accept.card : ℝ≥0∞) else 0
def ends {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) : Prop :=
  ∃ k : Nat, (trace d π ω k).terminal = true
def dataValid {p : Parameter} (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ 0 ≤ d.duration ∧ (∀ i j, 0 ≤ d.drive i j) ∧
  route d d.depot d.early d.duration ∧
  (∀ ω i t v, d.calls ω i = some (t,v) → 0 ≤ t ∧ t ≤ d.duration) ∧
  (d.mode ≠ .general → d.subtractOnlyNew = false) ∧
  (d.mode = .custom → Finite p.Location ∧ (∃ n : Int, d.waitTime = n) ∧
    ∀ i j, ∃ n : Nat, d.drive i j = n)
def feasible {p : Parameter} (d : Input p) (π : Plan p) :=
  (∀ k, @Measurable (State p) (Action p) d.stateSpace d.actionSpace (π k)) ∧
  (∀ ω k, active d π ω k → stepValid d π ω k) ∧
  (∀ᵐ ω ∂d.law, ends d π ω) ∧ Measurable (gain d π)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := dataValid
  feasible := feasible
  observe := fun _ π => π
  value := fun d π => ∫⁻ ω, gain d π ω ∂d.law
  sense := .max
end
end WholeReference
