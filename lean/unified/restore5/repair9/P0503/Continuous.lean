import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
P0503, general continuous problem in mathematical_model.tex, lines 7–54.
This is a separate history-policy interface. The exact layered benchmark
recursion remains in WholeReference. The probability below is built from
finite-step hitting events, not a discretization of waiting times.
-/
namespace TransitContinuous
noncomputable section
open Classical MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure Station (S I : Type) where
  site : S
  pending : Finset I

structure Arrival (S I : Type) where
  station : Station S I
  line : I

inductive Node (S I : Type)
  | station (s : Station S I)
  | arrival (a : Arrival S I)
  | ride (site : S) (line : I)

inductive Act | board | alight | wait deriving DecidableEq

structure Input (S I : Type) where
  origin : Station S I
  destination : Station S I
  deadline : ℝ
  waitDensity : S → I → ℝ → ℝ
  rideDensity : S → I → ℝ → ℝ
  successor : S → I → Arrival S I
  available : Arrival S I → Act → Prop

variable {S I : Type}

structure Observation (S I : Type) where
  atArrival : Arrival S I
  remaining : ℝ
  elapsed : ℝ

abbrev History (S I : Type) := List (Observation S I × Act)
abbrev Policy (S I : Type) := History S I → Observation S I → Act

def isDensity (g : ℝ → ℝ) : Prop :=
  (∀ u : ℝ, 0 ≤ u → 0 ≤ g u) ∧ IntegrableOn g (Set.Ici 0) ∧
  (∫ u in Set.Ici (0 : ℝ), g u) = 1

def dataOK (d : Input S I) : Prop :=
  0 ≤ d.deadline ∧ d.origin.pending.Nonempty ∧ d.destination.pending.Nonempty ∧
  ∀ s i, isDensity (d.waitDensity s i) ∧ isDensity (d.rideDensity s i)

/-- A terminal arrival without outgoing links fails. Its arbitrary fallback
action is never executed. The policy receives only past observations and actions. -/
def respectsLinks (d : Input S I) (π : Policy S I) : Prop :=
  ∀ h o, (∃ b, d.available o.atArrival b) → d.available o.atArrival (π h o)

def survive (g : ℝ → ℝ) (r : ℝ) := 1 - ∫ u in Set.Icc (0 : ℝ) r, g u

def pendingOK (d : Input S I) (s : Station S I) (r : ℝ) : Prop :=
  ∀ i ∈ s.pending, 0 < survive (d.waitDensity s.site i) r

def firstDensity (d : Input S I) (s : Station S I) (i : I) (r h : ℝ) : ℝ :=
  d.waitDensity s.site i (r+h) / survive (d.waitDensity s.site i) r *
  ∏ j ∈ s.pending.erase i, survive (d.waitDensity s.site j) (r+h) /
    survive (d.waitDensity s.site j) r

def arriving (s : Station S I) (i : I) : Arrival S I :=
  ⟨⟨s.site, s.pending.erase i⟩, i⟩

def afterChoice (a : Arrival S I) (r : ℝ) (b : Act) : Node S I × ℝ :=
  match b with
  | .board => (.ride a.station.site a.line, 0)
  | .wait | .alight => (.station a.station, r)

def hit (d : Input S I) (v : Node S I) (t : ℝ) : Prop :=
  0 ≤ t ∧ v = .station d.destination

/-- Success in at most n further transitions. Each choice consumes zero time,
and a fresh ride resets elapsed wait. All continuations have real budgets. -/
def withinSteps (d : Input S I) (π : Policy S I) :
    Nat → History S I → Node S I → ℝ → ℝ → ℝ
  | 0, _, v, t, _ => if hit d v t then 1 else 0
  | n+1, past, v, t, r =>
    if hit d v t then 1 else if t < 0 then 0 else
    match v with
    | .station s =>
      if pendingOK d s r then
        ∑ i ∈ s.pending, ∫ h in Set.Icc (0 : ℝ) t,
          firstDensity d s i r h *
            withinSteps d π n past (.arrival (arriving s i)) (t-h) (r+h)
      else 0
    | .arrival a =>
      let o : Observation S I := ⟨a,t,r⟩
      let b := π past o
      let next := afterChoice a r b
      if d.available a b then
        withinSteps d π n (past ++ [(o,b)]) next.1 t next.2
      else 0
    | .ride y i =>
      ∫ h in Set.Icc (0 : ℝ) t, d.rideDensity y i h *
        withinSteps d π n past (.arrival (d.successor y i)) (t-h) 0

/-- Explicit integration domain for history-dependent policies. Without it,
Lean's total integral could silently assign zero to an undefined integral. -/
def integralsOK (d : Input S I) (π : Policy S I) : Prop :=
  ∀ (n : Nat) (past : History S I) (t r : ℝ), 0 ≤ t → 0 ≤ r → t+r ≤ d.deadline →
    (∀ (s : Station S I), pendingOK d s r → ∀ i ∈ s.pending,
      IntegrableOn (fun h => firstDensity d s i r h *
        withinSteps d π n past (.arrival (arriving s i)) (t-h) (r+h)) (Set.Icc 0 t)) ∧
    (∀ y i, IntegrableOn (fun h => d.rideDensity y i h *
      withinSteps d π n past (.arrival (d.successor y i)) (t-h) 0) (Set.Icc 0 t))

def success (d : Input S I) (π : Policy S I) : ℝ :=
  sSup (Set.range (fun n => withinSteps d π n [] (.station d.origin) d.deadline 0))

def optimum (d : Input S I) : ℝ :=
  sSup {v | ∃ π, respectsLinks d π ∧ integralsOK d π ∧ v = success d π}

end
end TransitContinuous
