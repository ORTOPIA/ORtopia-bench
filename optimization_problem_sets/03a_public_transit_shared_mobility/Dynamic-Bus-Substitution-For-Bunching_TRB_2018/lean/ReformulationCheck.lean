import Init

namespace ReformulationCheck

/- At a fixed observed epoch, Trip and Spare are the operating and standby
indices. Shock indexes between-epoch sample outcomes. Using functions of
Shock for the successor state keeps the same pre-observation action. -/
variable {Trip Spare Shock R : Type} [Add R] [Sub R] [Mul R] [Neg R] [LE R]
  [LT R] [OfNat R 0] [OfNat R 1] [Max R]

structure Epoch (Trip Spare Shock R : Type) where
  delta : R
  timeLeft : Spare → R
  scheduled : Trip → R
  reached : Shock → Trip → R
  clearingTime : Shock → Trip → R
  occupancyNext : Shock → Trip → R
  sumTrip : (Trip → R) → R
  sumSpare : (Spare → R) → R
  stageCharge : (Spare → Trip → Bool) → R
  expected : (Shock → R) → R
  continuation : (Trip → R) → (Trip → R) → (Spare → R) → (Spare → R) → R

def bit (b : Bool) : R := if b then 1 else 0

def allowed (d : Epoch Trip Spare Shock R) (z : Spare → Trip → Bool) (u : Spare → Bool) : Prop :=
  (∀ n, d.sumSpare (fun m => bit (z m n)) ≤ 1) ∧
  ∀ m, d.sumTrip (fun n => bit (z m n)) ≤ bit (u m) ∧
    -(bit (u m)) < d.timeLeft m ∧ d.timeLeft m ≤ (d.timeLeft m + d.delta) * (1 - bit (u m))

def deviation (d : Epoch Trip Spare Shock R) (z : Spare → Trip → Bool) (s n) :=
  (1 - d.sumSpare (fun m => bit (z m n))) * (d.scheduled n - d.reached s n)

def residual (d : Epoch Trip Spare Shock R) (z : Spare → Trip → Bool) (_s : Shock) (m : Spare) :=
  (1 - d.sumTrip (fun n => bit (z m n))) * max (d.timeLeft m - d.delta) 0 +
  d.sumTrip (fun n => bit (z m n) * d.clearingTime _s n)

def retiringPosition (d : Epoch Trip Spare Shock R) (z : Spare → Trip → Bool) (s m) :=
  d.sumTrip (fun n => bit (z m n) * d.reached s n)

def score (d : Epoch Trip Spare Shock R) (z : Spare → Trip → Bool)
    (pos : Shock → Spare → R) :=
  d.stageCharge z + d.expected (fun s => d.continuation (deviation d z s)
    (d.occupancyNext s) (residual d z s) (pos s))

/-- For every action and continuation, the explicit successor location and
its eliminated form have the same Bellman action cost, including the printed
zero-location convention when a spare gets no assignment. -/
theorem equivalent (d : Epoch Trip Spare Shock R) (z : Spare → Trip → Bool)
    (u : Spare → Bool) (v : R) :
    (∃ pos, (∀ s m, pos s m = retiringPosition d z s m) ∧ allowed d z u ∧ score d z pos = v) ↔
    (allowed d z u ∧ score d z (retiringPosition d z) = v) := by
  constructor
  · rintro ⟨pos, hp, rest⟩
    have h : pos = retiringPosition d z := funext fun s => funext (hp s)
    subst pos
    exact rest
  · intro h
    exact ⟨retiringPosition d z, fun _ _ => rfl, h⟩

end ReformulationCheck

