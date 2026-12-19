import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  followers : Nat
  horizon : Nat
  recorded : Nat
abbrev Vehicle (p : Parameter) := Fin (p.followers+1)
abbrev Step (p : Parameter) := Fin p.horizon
abbrev Date (p : Parameter) := Fin (p.horizon+1)
abbrev State := Fin 2 → ℝ
structure Input (p : Parameter) where
  vehicle : Vehicle p
  nearest : Vehicle p
  incoming : Vehicle p → Finset (Vehicle p)
  dt : ℝ
  baseGap : ℝ
  headway : ℝ
  gain : ℝ
  beta : ℝ
  current : State
  received : Vehicle p → Date p → State
  sentSliding : Vehicle p → Date p → ℝ
  previous : Fin p.recorded → ℝ
  force : ℝ
  sliding : ℝ
  weight : Fin 2 → Fin 2 → ℝ
  actualInput : Set ℝ
  actualState : Set State
  tube : Set State
  feedback : Fin 2 → ℝ
  -- Only the disturbance image k_di W_i enters (14g). All real scalar
  -- multiples cover the source's unspecified gain, including W_i={0}.
  disturbanceGain : ℝ
  lowDist : ℝ
  highDist : ℝ
abbrev Plan (p : Parameter) := Step p → ℝ
structure Decision (p : Parameter) where
  u : Plan p
  state : Date p → State
abbrev Value (_ : Parameter) := ℝ

def error {p : Parameter} (d : Input p) (x : Decision p) (t : Date p) : ℝ :=
  let i := d.vehicle
  (∑ j ∈ d.incoming i, (x.state t 0 - d.received j t 0 +
    ((i.val:ℝ)-j.val)*(d.baseGap+d.headway*x.state t 1))) / (d.incoming i).card
def coupled {p : Parameter} (d : Input p) (x : Decision p) (t : Date p) : ℝ :=
  let s := error d x t + d.gain*d.dt*((∑ u, d.previous u)+(∑ u : Date p, if u ≤ t then error d x u else 0))
  d.beta ^ ((d.vehicle.val:Int)-(d.nearest.val:Int))*d.sentSliding d.nearest t-s
def quad (w : Fin 2 → Fin 2 → ℝ) (z : State) := ∑ i, ∑ j, z i*w i j*z j
def path {p : Parameter} (d : Input p) (j : Vehicle p) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ d.incoming b) 0 j

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < p.horizon ∧ d.vehicle ≠ 0 ∧ d.nearest ∈ d.incoming d.vehicle ∧
    (∀ v, path d v) ∧ (∃ numbering : Vehicle p → Nat, ∀ v j, j ∈ d.incoming v → numbering j < numbering v) ∧
    (∀ t, d.sentSliding 0 t=0) ∧ 0 < d.dt ∧ 0 < d.gain ∧ 0 < d.beta ∧ d.beta < 1 ∧
    d.lowDist ≤ d.highDist ∧ 0 < d.force ∧ 0 < d.sliding ∧ ∀ z : State, (∃ i, z i ≠ 0) → 0 < quad d.weight z
  feasible := fun d x => x.state 0 = d.current ∧
    (∀ t, x.state t.succ 0 = x.state t.castSucc 0+d.dt*x.state t.castSucc 1 ∧
         x.state t.succ 1 = x.state t.castSucc 1+d.dt*x.u t ∧
         ∀ z ∈ d.tube, ∀ e : ℝ, d.lowDist ≤ e → e ≤ d.highDist →
           x.u t + (∑ i, d.feedback i*z i)+d.disturbanceGain*e ∈ d.actualInput) ∧
    (∀ t z, z ∈ d.tube → (fun i => x.state t i + z i) ∈ d.actualState) ∧ coupled d x (Fin.last _) = 0
  observe := fun _ x => x.u
  value := fun d x => ∑ t, (Real.sqrt (d.sliding*(coupled d x t.castSucc)^2) + Real.sqrt (d.force*(x.u t)^2) +
    Real.sqrt (quad d.weight (fun i => x.state t.castSucc i-d.received d.vehicle t.castSucc i)))
  sense := .min

end
end WholeReference
