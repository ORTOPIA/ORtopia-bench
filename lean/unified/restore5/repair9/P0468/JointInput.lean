import SelectedModel

/-!
Optional joint arrival and service input for P0468.

Keep LearningQueues.Input and LearningQueues.model intact.  The supplied-law
branch below exposes a first-completion query for a dedicated queue initially
empty, with class i routed to an idle server j and no other traffic at j.
The service index is zero-based. This query does not solve general routing.
-/
namespace LearningQueues.JointInput

open MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {p : Parameter}

/-- An increment of one type's count on (left,right]. -/
structure Window (p : Parameter) where
  typ : I p
  left : ℝ
  right : ℝ
  k : ℕ
  left_nonneg : 0 ≤ left
  ordered : left ≤ right

def apart (a b : Window p) : Prop :=
  a.typ ≠ b.typ ∨ a.right ≤ b.left ∨ b.right ≤ a.left

def poissonMass (d : Input p) (a : Window p) : ℝ :=
  let m := d.arrival a.typ * (a.right - a.left)
  Real.exp (-m) * m ^ a.k / (a.k.factorial : ℝ)

/-- Both families live on the same measured space.  Count n+1 is reached
exactly at the n-th (zero-based) arrival time.  The two finite-dimensional
laws impose no factorization between the arrival and service families. -/
structure Process (d : Input p) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  rates : ∀ i, 0 < d.arrival i ∧ 0 < d.service i
  count : I p → ℝ → Ω → ℕ
  arrival : I p → ℕ → Ω → ℝ
  duration : I p → ℕ → Ω → ℝ
  countMeas : ∀ i t, Measurable (count i t)
  arrivalMeas : ∀ i n, Measurable (arrival i n)
  durationMeas : ∀ j n, Measurable (duration j n)
  paths : ∀ᵐ ω ∂law, ∀ i,
    count i 0 ω = 0 ∧
    (∀ n, 0 < arrival i n ω ∧ arrival i n ω < arrival i (n+1) ω) ∧
    (∀ n, 0 < duration i n ω) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ n, n < count i t ω ↔ arrival i n ω ≤ t)
  /-- Joint masses for any finite collection of disjoint increments.
  Intervals for different types may overlap. -/
  increments : ∀ (m : ℕ) (a : Fin m → Window p),
    (∀ k l, k ≠ l → apart (a k) (a l)) →
    law {ω | ∀ k, count (a k).typ (a k).right ω -
        count (a k).typ (a k).left ω = (a k).k} =
      ENNReal.ofReal (∏ k, poissonMass d (a k))
  /-- Finite joint survival functions for distinct (server,job) pairs. -/
  survival : ∀ (m : ℕ) (idx : Fin m → I p × ℕ), Function.Injective idx →
    ∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k) →
    law {ω | ∀ k, u k < duration (idx k).1 (idx k).2 ω} =
      ENNReal.ofReal (∏ k, Real.exp (-(d.service (idx k).1 * u k)))

variable {d : Input p} {Ω : Type} [MeasurableSpace Ω]

def firstEvent (x : Process d Ω) (i j : I p) (t : ℝ) : Set Ω :=
  {ω | x.arrival i 0 ω + x.duration j 0 ω ≤ t}

theorem firstEvent_measurable (x : Process d Ω) (i j : I p) (t : ℝ) :
    MeasurableSet (firstEvent x i j t) := by
  exact measurableSet_le ((x.arrivalMeas i 0).add (x.durationMeas j 0)) measurable_const

theorem firstEvent_mono (x : Process d Ω) (i j : I p) {s t : ℝ} (h : s ≤ t) :
    x.law (firstEvent x i j s) ≤ x.law (firstEvent x i j t) := by
  apply measure_mono
  intro ω hω
  change x.arrival i 0 ω + x.duration j 0 ω ≤ s at hω
  exact le_trans hω h

def jointFirst (x : Process d Ω) (i j : I p) (t : ℝ) : ℝ :=
  (x.law (firstEvent x i j t)).toReal

/-- Package the underlying sample space together with its sigma algebra. -/
structure Law (d : Input p) where
  sample : Type
  space : MeasurableSpace sample
  process : @Process p d sample space

structure Extended (p : Parameter) where
  original : Input p
  joint : Option (Law original) := none

def independent (d : Input p) : Extended p := ⟨d, none⟩
def supplied (x : Law d) : Extended p := ⟨d, some x⟩

/-- Dedicated first job, independent exponential interarrival and duration. -/
def independentFirst (d : Input p) (i j : I p) (t : ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) t, d.arrival i * Real.exp (-(d.arrival i * u)) *
    (1 - Real.exp (-(d.service j * (t - u))))

def firstCompletion (e : Extended p) (i j : I p) (t : ℝ) : ℝ :=
  match e.joint with
  | none => independentFirst e.original i j t
  | some x => @jointFirst p e.original x.sample x.space x.process i j t

/-- Expose the released superposed-clock computation only in its original
independent setting. Joint inputs need their own queue evolution for general
completion counts. -/
def originalDepartures (e : Extended p) (i j : I p) (t : ℝ) : Option ℝ :=
  match e.joint with
  | none => some (LearningQueues.departures e.original i j t)
  | some _ => none

end
end LearningQueues.JointInput
