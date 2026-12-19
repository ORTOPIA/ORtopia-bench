import Init

namespace ReformulationCheck

/- T is cumulative processing time by job type, resource sharing is built
into busyTime's incidence-restricted sum. Integer counts retain subtraction
and the nonnegative state test. All paths are indexed by sample and time. -/
abbrev Service (Job Ω Time R : Type) := Job → Ω → Time → R
abbrev Queues (Job Ω Time : Type) := Job → Ω → Time → Int

structure System (Job Resource Ω Time R Value : Type) where
  now : Time → R
  initial : Job → Ω → Int
  arrivals : Job → Ω → Time → Int
  completions : Job → Ω → R → Int
  renewalTime : Job → Ω → Int → R
  sumResource : Resource → (Job → R) → R
  sumWaiting : Resource → (Job → Int) → Int
  heavy : Resource → Prop
  regularFromZero : (Time → R) → Prop
  measurable : (Ω → R) → Prop
  idlingIncreases : (Time → R) → Time → Prop
  discountedScaledHolding : Queues Job Ω Time → Value

variable {J I Ω T R V : Type} [Sub R] [LE R] [LT R]

def idle (d : System J I Ω T R V) (s : Service J Ω T R) (i o t) :=
  d.now t - d.sumResource i (fun j => s j o t)

def queue (d : System J I Ω T R V) (s : Service J Ω T R) (j o t) :=
  d.initial j o + d.arrivals j o t - d.completions j o (s j o t)

def admissible (d : System J I Ω T R V) (s : Service J Ω T R)
    (idleness : I → Ω → T → R) (q : Queues J Ω T) : Prop :=
  (∀ j t, d.measurable (fun o => s j o t)) ∧
  (∀ j o, d.regularFromZero (s j o)) ∧
  (∀ i o, d.regularFromZero (idleness i o)) ∧
  (∀ j o t, 0 ≤ q j o t ∧
     d.renewalTime j o (d.completions j o (s j o t)) ≤ s j o t ∧
     s j o t < d.renewalTime j o (d.completions j o (s j o t) + 1)) ∧
  (∀ i, d.heavy i → ∀ o t, d.idlingIncreases (idleness i o) t ↔
     d.sumWaiting i (fun j => q j o t) = 0)

/-- Pinning a target discounted holding cost, the full balance formulation
and the policy-only formulation have exactly the same service allocations. -/
theorem equivalent (d : System J I Ω T R V) (s : Service J Ω T R) (value : V) :
    (∃ idleness q, (∀ i o t, idleness i o t = idle d s i o t) ∧
       (∀ j o t, q j o t = queue d s j o t) ∧
       admissible d s idleness q ∧ d.discountedScaledHolding q = value) ↔
    (admissible d s (idle d s) (queue d s) ∧ d.discountedScaledHolding (queue d s) = value) := by
  constructor
  · rintro ⟨idleness, q, hi, hq, rest⟩
    have hid : idleness = idle d s := funext fun i => funext fun o => funext (hi i o)
    have hstate : q = queue d s := funext fun j => funext fun o => funext (hq j o)
    subst idleness
    subst q
    exact rest
  · intro h
    exact ⟨idle d s, queue d s, fun _ _ _ => rfl, fun _ _ _ => rfl, h⟩

end ReformulationCheck

