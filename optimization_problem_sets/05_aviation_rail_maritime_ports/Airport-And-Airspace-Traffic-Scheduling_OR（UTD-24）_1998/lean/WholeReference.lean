import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  flights : Nat
  airports : Nat
  sectors : Nat
  horizon : Nat
  intermediate : Fin flights → Nat
abbrev F (p : Parameter) := Fin p.flights
abbrev K (p : Parameter) := Fin p.airports
abbrev J (p : Parameter) := Fin p.sectors
abbrev Stage {p : Parameter} (f : F p) := Fin (p.intermediate f + 2)
abbrev Leg {p : Parameter} (f : F p) := Fin (p.intermediate f + 1)
private def lastStage {p : Parameter} (f : F p) : Stage f := Fin.last (p.intermediate f + 1)
structure Input (p : Parameter) where
  origin : F p → K p
  destination : F p → K p
  sector : (f : F p) → Fin (p.intermediate f) → J p
  connection : F p → F p → Bool
  low : (f : F p) → Stage f → Int
  high : (f : F p) → Stage f → Int
  transit : (f : F p) → Leg f → Nat
  turnaround : F p → Nat
  scheduledDeparture : F p → Int
  scheduledArrival : F p → Int
  groundCost : F p → ℝ
  airCost : F p → ℝ
  departCap : K p → Fin p.horizon → Nat
  arriveCap : K p → Fin p.horizon → Nat
  sectorCap : J p → Fin p.horizon → Nat
abbrev Plan (p : Parameter) := (f : F p) → Stage f → Int → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : Int := if b then 1 else 0
private def tick {h : Nat} (t : Fin h) : Int := (t.val : Int) + 1
private def change {p : Parameter} (w : Plan p) (f : F p) (j : Stage f) (t : Int) : Int :=
  bit (w f j t) - bit (w f j (t - 1))
private def inWindow {p : Parameter} (d : Input p) (f : F p) (j : Stage f) (t : Int) : Prop :=
  d.low f j ≤ t ∧ t ≤ d.high f j
private def timeAt {p : Parameter} (w : Plan p) (f : F p) (j : Stage f) : Int :=
  ∑ t : Fin p.horizon, tick t * change w f j (tick t)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ f j, 1 ≤ d.low f j ∧ d.low f j ≤ d.high f j ∧ d.high f j ≤ p.horizon) ∧
    (∀ f i, 0 < d.transit f i) ∧
    (∀ f g, d.connection f g = true → d.destination f = d.origin g)
  feasible := fun d w =>
    (∀ f j t, (t < d.low f j → w f j t = false) ∧ (d.high f j ≤ t → w f j t = true)) ∧
    (∀ k t, (∑ f, if d.origin f = k then change w f 0 (tick t) else 0) ≤ d.departCap k t) ∧
    (∀ k t, (∑ f, if d.destination f = k then change w f (lastStage f) (tick t) else 0) ≤ d.arriveCap k t) ∧
    (∀ j t, (∑ f, ∑ i : Fin (p.intermediate f), if d.sector f i = j then
      bit (w f i.succ.castSucc (tick t)) - bit (w f i.succ.succ (tick t)) else 0) ≤ d.sectorCap j t) ∧
    (∀ f (i : Leg f) t, inWindow d f i.castSucc t →
      bit (w f i.succ (t + d.transit f i)) ≤ bit (w f i.castSucc t)) ∧
    (∀ f g t, d.connection f g = true → inWindow d g 0 t →
      bit (w g 0 t) ≤ bit (w f (lastStage f) (t - d.turnaround f))) ∧
    (∀ f j t, inWindow d f j t → bit (w f j (t - 1)) ≤ bit (w f j t))
  observe := fun _ w => w
  value := fun d w => ∑ f,
    let ground := timeAt w f 0 - d.scheduledDeparture f
    let air := timeAt w f (lastStage f) - d.scheduledArrival f - ground
    d.groundCost f * (ground : ℝ) + d.airCost f * (air : ℝ)
  sense := .min
end
end WholeReference
