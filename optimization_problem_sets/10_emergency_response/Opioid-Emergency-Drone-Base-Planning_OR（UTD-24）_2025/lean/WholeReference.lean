import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  requests : Nat
  bases : Nat
abbrev I (p : Parameter) := Fin p.requests
abbrev J (p : Parameter) := Fin p.bases
structure Input (p : Parameter) where
  eligible : I p → J p → Bool
  pair : J p → I p → I p → Bool
  arrivalRate : I p → ℝ
  expectedService : I p → J p → ℝ
  service : I p → J p → ℝ
  distance : I p → J p → ℝ
  speed : ℝ
  margin : ℝ
  droneTotal : Nat
  baseLimit : Nat
  upperLoad : J p → Fin 2 → ℝ
  upperShare : I p → J p → ℝ
structure Plan (p : Parameter) where
  opened : J p → Bool
  assigned : I p → J p → Bool
  config : J p → Fin 2 → Bool
  load : J p → Fin 2 → ℝ
  share : I p → J p → Fin 2 → ℝ
  delay : I p → J p → Fin 2 → ℝ
  joint : J p → I p → I p → ℝ
  jointLoad : J p → I p → I p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def fleet {p : Parameter} (x : Plan p) (j : J p) : ℝ :=
  bit (x.config j 0) + 2*bit (x.config j 1)
private def mc (quantity gate load upper : ℝ) : Prop :=
  0 ≤ quantity ∧ upper*(gate-1)+load ≤ quantity ∧ quantity ≤ upper*gate ∧ quantity ≤ load

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.speed ∧ (∀ i, 0 ≤ d.arrivalRate i) ∧ 0 < (∑ i, d.arrivalRate i) ∧
    (∀ j m, 0 < d.upperLoad j m) ∧ (∀ i j, d.eligible i j = true → 0 ≤ d.upperShare i j) ∧
    (∀ j l t, d.pair j l t = true → d.eligible l j = true ∧ d.eligible t j = true)
  feasible := fun d x =>
    (∀ i j, (d.eligible i j = false → x.assigned i j = false ∧ ∀ m, x.share i j m = 0 ∧ x.delay i j m = 0) ∧
      bit (x.assigned i j) ≤ bit (x.opened j)) ∧
    (∀ j, (∑ i, d.arrivalRate i * bit (x.assigned i j) * d.expectedService i j) ≤ fleet x j - d.margin ∧
      bit (x.opened j) ≤ fleet x j ∧ fleet x j ≤ 2*bit (x.opened j) ∧
      (∑ m, bit (x.config j m)) ≤ 1 ∧ (∑ m, bit (x.config j m)) = bit (x.opened j)) ∧
    (∑ j, fleet x j) = (d.droneTotal : ℝ) ∧ (∀ i, (∑ j, bit (x.assigned i j)) = 1) ∧
    (∑ j, bit (x.opened j)) ≤ (d.baseLimit : ℝ) ∧
    (∀ j, x.load j 0 = (∑ i, (d.arrivalRate i * x.share i j 0 * d.service i j +
       d.arrivalRate i * bit (x.assigned i j) * (d.service i j)^2)) ∧
      4*x.load j 1 = (∑ i, (d.arrivalRate i)^2*d.service i j *
        (x.share i j 1*d.service i j + bit (x.assigned i j)*(d.service i j)^2)) +
        2 * (∑ l, ∑ t, d.arrivalRate l * d.arrivalRate t * d.service t j *
        (x.joint j l t * (d.service l j)^2 + x.jointLoad j l t*d.service l j)) ∧
      x.load j 1 ≤ x.load j 0) ∧
    (∀ i j m, d.eligible i j = true → mc (x.share i j m) (bit (x.assigned i j)) (x.load j m) (d.upperLoad j m)) ∧
    (∀ j l t, if d.pair j l t then
      0 ≤ x.joint j l t ∧ bit (x.assigned l j) + bit (x.assigned t j) - 1 ≤ x.joint j l t ∧
      x.joint j l t ≤ bit (x.assigned l j) ∧ x.joint j l t ≤ bit (x.assigned t j) ∧
      mc (x.jointLoad j l t) (x.joint j l t) (x.load j 1) (d.upperLoad j 1)
      else x.joint j l t = 0 ∧ x.jointLoad j l t = 0) ∧
    (∀ i j, d.eligible i j = true →
      mc (x.delay i j 0) (bit (x.config j 0)) (x.share i j 0) (d.upperShare i j) ∧
      x.delay i j 1 = x.share i j 1) ∧
    (∀ j m, 0 ≤ x.load j m ∧ x.load j m / d.upperLoad j m ≤ ∑ k, bit (x.config j k))
  observe := fun _ x => x
  value := fun d x =>
    let total := ∑ i, d.arrivalRate i
    ∑ i, ∑ j, (bit (x.assigned i j)*d.distance i j*d.arrivalRate i/(d.speed*total) +
      (x.delay i j 0/2 + x.delay i j 1/2)*d.arrivalRate i/total)
  sense := .min
end
end WholeReference
