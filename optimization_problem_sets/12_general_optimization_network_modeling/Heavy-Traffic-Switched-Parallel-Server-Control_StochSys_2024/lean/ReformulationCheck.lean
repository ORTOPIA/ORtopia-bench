import Init

namespace ReformulationCheck

/- Bool indexes the two classes and separately the two servers. Keep
potential service counts on each activity's *own* cumulative service clock.
The same observed departure process also enters the policy's information. -/
abbrev Allocation (Ω T R : Type) := Bool → Bool → Ω → T → R
abbrev Departures (Ω T : Type) := Bool → Bool → Ω → T → Int
abbrev Population (Ω T : Type) := Bool → Ω → T → Int

structure System (Ω T R V : Type) where
  clock : T → R
  arrivals : Bool → Ω → T → Int
  potential : Bool → Bool → Ω → R → Int
  nonnegativeMonotoneContinuousFromZero : (T → R) → Prop
  oneLipschitz : (T → R) → Prop
  adaptedToArrivalDepartureAndRandomizer : Allocation Ω T R → Departures Ω T → Prop
  integratedEffortWithinServerCapacity : Allocation Ω T R → Prop
  discountedHolding : Population Ω T → V

variable {Ω T R V : Type} [Add R] [Sub R]

def completed (d : System Ω T R V) (s : Allocation Ω T R) (i k o t) :=
  d.potential i k o (s i k o t)

def population (d : System Ω T R V) (deps : Departures Ω T) (i o t) :=
  d.arrivals i o t - (deps i false o t + deps i true o t)

def idleness (d : System Ω T R V) (s : Allocation Ω T R) (k o t) :=
  d.clock t - (s false k o t + s true k o t)

def valid (d : System Ω T R V) (s : Allocation Ω T R) (deps : Departures Ω T) : Prop :=
  d.integratedEffortWithinServerCapacity s ∧
  (∀ i k o, d.nonnegativeMonotoneContinuousFromZero (s i k o) ∧ d.oneLipschitz (s i k o)) ∧
  (∀ k o, d.nonnegativeMonotoneContinuousFromZero (idleness d s k o)) ∧
  (∀ i o t, 0 ≤ population d deps i o t) ∧ d.adaptedToArrivalDepartureAndRandomizer s deps

/-- Eliminating the four departure paths preserves both the information used
for admissibility and the discounted cost of the same allocation. -/
theorem equivalent (d : System Ω T R V) (s : Allocation Ω T R) (v : V) :
    (∃ deps, (∀ i k o t, deps i k o t = completed d s i k o t) ∧
       valid d s deps ∧ d.discountedHolding (population d deps) = v) ↔
    (valid d s (completed d s) ∧ d.discountedHolding (population d (completed d s)) = v) := by
  constructor
  · rintro ⟨deps, hdep, h⟩
    have he : deps = completed d s :=
      funext fun i => funext fun k => funext fun o => funext (hdep i k o)
    subst deps
    exact h
  · intro h
    exact ⟨completed d s, fun _ _ _ _ => rfl, h⟩

end ReformulationCheck

