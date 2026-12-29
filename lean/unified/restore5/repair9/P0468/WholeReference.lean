import Revenue

/-! P0468. The original reference remains an exact branch for independent
clocks. Joint runs must arise from a single observable policy. The seed is
independent private randomization, not an oracle for arrivals or service. -/
namespace WholeReference
open LearningQueues.JointInput LearningQueues.JointInput.Revenue
open MeasureTheory Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  network : LearningQueues.Parameter
  Sample : Type
  space : MeasurableSpace Sample

instance (p : Parameter) : MeasurableSpace p.Sample := p.space

abbrev Agent (p : Parameter) := LearningQueues.I p.network
abbrev Key (p : Parameter) := Agent p × Agent p × ℕ
abbrev Times (p : Parameter) := Agent p → ℕ → ℝ
variable {p : Parameter}

structure Environment (p : Parameter) (b : LearningQueues.Input p.network) where
  process : Process b p.Sample
  seed : p.Sample → ℝ
  payoff : Key p → p.Sample → Bool

structure Input (p : Parameter) where
  original : LearningQueues.Input p.network
  joint : Option (Environment p original)
  horizon : Option ℝ

variable {b : LearningQueues.Input p.network}

def pathsOf (e : Environment p b) (ω : p.Sample) : Times p × Times p :=
  (fun i n => e.process.arrival i n ω, fun j k => e.process.duration j k ω)

/-- Finite Bernoulli intersection probabilities, jointly with any event
of the two path families and any private seed event. Complements follow
by inclusion-exclusion. No arrival/service independence is imposed. -/
def validNoise (e : Environment p b) : Prop :=
  Measurable e.seed ∧
  (∀ k, MeasurableSet {ω | e.payoff k ω = true}) ∧
  ∀ A : Set (Times p × Times p), MeasurableSet A →
  ∀ B : Set ℝ, MeasurableSet B → ∀ F : Finset (Key p),
    e.process.law {ω | pathsOf e ω ∈ A ∧ e.seed ω ∈ B ∧ ∀ k ∈ F, e.payoff k ω = true} =
      e.process.law {ω | pathsOf e ω ∈ A} * e.process.law {ω | e.seed ω ∈ B} *
        ∏ k ∈ F, ENNReal.ofReal (b.trueMean k.1 k.2.1)

/-- A negative timestamp denotes a hidden arrival or unfinished job.
Completed records give completion time, server, and realized payoff. -/
abbrev Seen (p : Parameter) :=
  ℝ × Times p × (Agent p → ℕ → ℝ × ℕ × ℕ)
abbrev Rule (p : Parameter) :=
  ℝ → Seen p → Agent p → ℕ → Option (Start p.network)

def seen (e : Environment p b) (r : Run e.process) (t : ℝ) (ω : p.Sample) : Seen p :=
  (e.seed ω,
   fun i n => if e.process.arrival i n ω ≤ t then e.process.arrival i n ω else -1,
   fun i n => match r.dispatch i n ω with
     | none => (-1, 0, 0)
     | some z =>
       if finish e.process ω z ≤ t then
         (finish e.process ω z, z.server.val, if e.payoff (i,z.server,z.slot) ω then 1 else 0)
       else (-1, 0, 0))

def started (z : Option (Start p.network)) (t : ℝ) : Option (Start p.network) :=
  match z with
  | none => none
  | some a => if a.time ≤ t then some a else none

/-- A nonanticipating controller reconstructs all starts through t using
only the seed, arrivals through t, and already completed services. Positive
durations prevent a start from revealing its own outcome at that instant. -/
def adapted (e : Environment p b) (r : Run e.process) (u : Rule p) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ i n j k,
    MeasurableSet {h : Seen p | ∃ z, u t h i n = some z ∧ z.server = j ∧ z.slot = k}) ∧
  ∀ᵐ ω ∂e.process.law, ∀ t : ℝ, 0 ≤ t → ∀ i n,
    u t (seen e r t ω) i n = started (p := p) (r.dispatch i n ω) t

structure Plan (p : Parameter) where
  controller : Option (Rule p)
  limits : Option (LearningQueues.Flow p.network)

abbrev Value (_p : Parameter) := ℝ

structure JointRun (e : Environment p b) where
  controller : Rule p
  trace : Run e.process
  limits : Option (LearningQueues.Flow p.network)

abbrev Raw (d : Input p) := Sum (LearningQueues.Flow p.network)
  ((e : Environment p d.original) × JointRun e)

def accepts (d : Input p) : Prop :=
  match d.joint with
  | none => d.horizon = none ∧ (LearningQueues.model p.network).accepts d.original
  | some e => 0 < p.network.order ∧ 0 ≤ d.original.epsilon ∧
    (∀ i j, 0 ≤ d.original.trueMean i j ∧ d.original.trueMean i j ≤ 1) ∧
    validNoise e ∧ ∀ t, d.horizon = some t → 0 < t

def jointOK (d : Input p) (e : Environment p d.original) (r : JointRun e) : Prop :=
  d.joint = some e ∧ adapted e r.trace r.controller ∧ stable r.trace ∧ workload r.trace ∧
  match d.horizon, r.limits with
  | none, some f => lineLimits r.trace f ∧
      longRun r.trace (LearningQueues.rewardRate d.original f)
  | some t, none => 0 < t
  | _, _ => False

def feasible (d : Input p) : Raw d → Prop
  | .inl f => d.joint = none ∧ d.horizon = none ∧
      (LearningQueues.model p.network).feasible d.original f
  | .inr ⟨e,r⟩ => jointOK d e r

def observe (d : Input p) : Raw d → Plan p
  | .inl f => ⟨none, some f⟩
  | .inr ⟨_,r⟩ => ⟨some r.controller, r.limits⟩

def value (d : Input p) : Raw d → Value p
  | .inl f => (LearningQueues.model p.network).value d.original f
  | .inr ⟨_,r⟩ =>
    match d.horizon, r.limits with
    | none, some f => LearningQueues.rewardRate d.original f
    | some t, none => cumulative r.trace t / t
    | _, _ => 0 -- infeasible tags

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := Raw
  accepts := accepts
  feasible := feasible
  observe := observe
  value := value
  sense := .max

def fromIndependent (p : Parameter) (d : LearningQueues.Input p.network) : Input p :=
  ⟨d, none, none⟩

theorem independent_roundtrip (p : Parameter) (d : LearningQueues.Input p.network) :
    (fromIndependent p d).original = d := rfl

end
end WholeReference
