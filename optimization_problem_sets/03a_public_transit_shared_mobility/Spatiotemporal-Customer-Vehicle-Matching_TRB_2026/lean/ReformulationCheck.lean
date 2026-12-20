import Init

namespace ReformulationCheck

/- The time type indexes the planning horizon and Zone the fixed partition.
Both formulations use the same source kernels (including the source's choice
of endpoint conventions), zonal sum and definite integral. -/
variable {Time Zone R : Type} [Add R] [Sub R] [Mul R] [Div R] [LE R]
  [OfNat R 0] [OfNat R 1] [OfNat R 2]

structure Schedule (Time Zone R : Type) where
  interval : Time → R
  radius : Time → Zone → R
  demand : Time → Zone → R
  supply : Time → Zone → R

structure Data (Time Zone R : Type) where
  start : Time
  finish : Time
  horizon : R
  volume : Zone → R
  demand0 : Zone → R
  supply0 : Zone → R
  arrivals : Time → Zone → R
  vehicles : Time → Zone → R
  derivative : (Time → R) → Time → R
  differentiable : (Time → R) → Prop
  probability : R → R → R → R → R
  distance : R → R → R → R → R
  sumZone : (Zone → R) → R
  integrate : (Time → R) → R

def probabilityAt (d : Data Time Zone R) (x : Schedule Time Zone R) (t z) :=
  d.probability (x.demand t z) (x.supply t z) (x.radius t z) (d.volume z)

def outflow (d : Data Time Zone R) (x : Schedule Time Zone R) (t z) :=
  probabilityAt d x t z * x.demand t z / x.interval t

def admissibleBounds (d : Data Time Zone R) (x : Schedule Time Zone R) : Prop :=
  (∀ z, x.demand d.start z = d.demand0 z ∧ x.supply d.start z = d.supply0 z) ∧
  (∀ z, d.differentiable (fun s => x.demand s z) ∧ d.differentiable (fun s => x.supply s z)) ∧
  ∀ t z, 0 ≤ x.demand t z ∧ x.demand t z ≤ x.supply t z ∧ 1 / (d.arrivals t z * d.volume z) ≤ x.interval t ∧
    x.interval t ≤ d.horizon ∧ 0 ≤ x.radius t z ∧ x.radius t z ≤ 1

def balances (d : Data Time Zone R) (x : Schedule Time Zone R) (matched : Time → Zone → R) : Prop :=
  ∀ t z, d.derivative (fun s => x.demand s z) t = d.arrivals t z - matched t z ∧
         d.derivative (fun s => x.supply s z) t = d.vehicles t z - matched t z

def cost (d : Data Time Zone R) (x : Schedule Time Zone R) :=
  d.sumZone (fun z => (x.demand d.finish z + x.supply d.finish z) * d.volume z) +
  d.integrate (fun t => d.sumZone (fun z =>
    let p := probabilityAt d x t z
    let dist := d.distance (x.demand t z) (x.supply t z) (x.radius t z) (d.volume z)
    x.demand t z * p * dist / x.interval t + d.arrivals t z * x.interval t / 2 +
    x.demand t z * (1 - p)))

/-- Lift a trajectory with an explicit common match-flow field, or project the
field out. Both sides retain its control, state path and the value to minimize. -/
theorem equivalent (d : Data Time Zone R) (x : Schedule Time Zone R) (v : R) :
    (admissibleBounds d x ∧ balances d x (outflow d x) ∧ cost d x = v) ↔
    ∃ flow : Time → Zone → R, (∀ t z, flow t z = outflow d x t z) ∧
      admissibleBounds d x ∧ balances d x flow ∧ cost d x = v := by
  constructor
  · intro h
    exact ⟨outflow d x, fun _ _ => rfl, h⟩
  · rintro ⟨flow, h, rest⟩
    have identities : flow = outflow d x := funext fun t => funext (h t)
    subst flow
    exact rest

end ReformulationCheck

