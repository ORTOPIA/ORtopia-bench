import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WaitAndRouting
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  otherLocations : Nat
  scenarios : Nat
  epochBound : Nat -- positive integral action times bound the number of actions by the working-day length
abbrev L (p : Parameter) := Fin (p.otherLocations+1)
abbrev O (p : Parameter) := Fin p.scenarios
structure State (p : Parameter) where
  pos : L p
  time : ℝ
  pending : Finset (L p)
  newCalls : Finset (L p)
structure Action (p : Parameter) where
  accept : Finset (L p)
  dest : L p
abbrev Plan (p : Parameter) := Nat → State p → Action p
structure Input (p : Parameter) where
  depot : L p
  early : Finset (L p)
  duration : ℝ
  waitTime : ℝ
  drive : L p → L p → ℝ
  probability : O p → ℝ
  calls : O p → List (ℝ × L p) -- complete, external joint law of the timed arrivals
  eventTimes : Finset ℝ
def travel {p : Parameter} (d : Input p) : L p → List (L p) → ℝ
  | i,[] => d.drive i d.depot
  | i,j::xs => d.drive i j + travel d j xs
def route {p : Parameter} (d : Input p) (start : L p) (needed : Finset (L p)) (budget : ℝ) :=
  ∃ xs : List (L p), xs.Nodup ∧ xs.toFinset=needed.erase start ∧ travel d start xs ≤ budget
def initial {p : Parameter} (d : Input p) : State p := ⟨d.depot,0,d.early,∅⟩
def ok {p : Parameter} (d : Input p) (s : State p) (a : Action p) : Prop :=
  let work := s.pending ∪ a.accept
  a.accept ⊆ s.newCalls ∧ (a.dest ∈ work ∨ a.dest=s.pos ∨ a.dest=d.depot) ∧
  (a.dest=d.depot → work.erase s.pos=∅) ∧
  s.time+(if a.dest=s.pos then d.waitTime else d.drive s.pos a.dest) ≤ d.duration ∧
  if a.dest=s.pos then route d s.pos work (d.duration-s.time-d.waitTime)
  else route d a.dest (work.erase s.pos) (d.duration-s.time-d.drive s.pos a.dest)
def after {p : Parameter} (d : Input p) (o : O p) (s : State p) (a : Action p) : State p :=
  let work := s.pending ∪ a.accept
  let finish := s.time+if a.dest=s.pos then d.waitTime else d.drive s.pos a.dest
  let calls := ((d.calls o).filter fun e => decide (s.time<e.1 ∧ e.1 ≤ finish)).map Prod.snd
  ⟨a.dest,finish,if a.dest=s.pos then work else work.erase s.pos,calls.toFinset⟩
def stopped {p : Parameter} (d : Input p) (s : State p) (a : Action p) :=
  a.dest=d.depot ∧ (a.dest ≠ s.pos ∨ s.time+d.waitTime=d.duration) ∧
  (if a.dest=s.pos then s.pending ∪ a.accept else (s.pending ∪ a.accept).erase s.pos)=∅
attribute [local instance] Classical.propDecidable
def policyOK {p : Parameter} (d : Input p) (o : O p) (a : Plan p) : Nat → Nat → State p → Prop
  | 0,_,_ => False
  | n+1,k,s => ok d s (a k s) ∧ (stopped d s (a k s) ∨ policyOK d o a n (k+1) (after d o s (a k s)))
def served {p : Parameter} (d : Input p) (o : O p) (a : Plan p) : Nat → Nat → State p → Nat
  | 0,_,_ => 0
  | n+1,k,s => (a k s).accept.card + if stopped d s (a k s) then 0 else served d o a n (k+1) (after d o s (a k s))
def batch {p : Parameter} (d : Input p) (o : O p) (t : ℝ) : Finset (L p) :=
  (((d.calls o).filter fun e => e.1=t).map Prod.snd).toFinset
def independentEpochs {p : Parameter} (d : Input p) := ∀ pattern : ℝ → Finset (L p),
  (∑ o, if ∀ t ∈ d.eventTimes, batch d o t=pattern t then d.probability o else 0) =
    ∏ t ∈ d.eventTimes, ∑ o, if batch d o t=pattern t then d.probability o else 0
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0<p.epochBound ∧ d.duration=p.epochBound ∧ (∃ n : Nat, 0<n ∧ d.waitTime=n) ∧
    (∀ i, d.drive i i=0) ∧ (∀ i j, i ≠ j → ∃ n : Nat, 0<n ∧ d.drive i j=n) ∧ independentEpochs d ∧
    route d d.depot d.early d.duration ∧ (∑ o, d.probability o)=1 ∧
    ∀ o, 0 < d.probability o ∧ ((d.calls o).map Prod.snd).Nodup ∧ ∀ e ∈ d.calls o,
      e.2 ∉ d.early ∧ e.1 ∈ d.eventTimes ∧ 0<e.1 ∧ e.1 ≤ d.duration
  feasible := fun d a => ∀ o, policyOK d o a p.epochBound 0 (initial d)
  observe := fun _ a => a
  value := fun d a => ∑ o, d.probability o*(served d o a p.epochBound 0 (initial d):ℝ)
  sense := .max
theorem waitingKeepsAccepted {p : Parameter} (d : Input p) (o : O p) (s : State p) (a : Action p)
    (h : a.dest=s.pos) : (after d o s a).pending=s.pending ∪ a.accept := by simp [after,h]

end
end WaitAndRouting
