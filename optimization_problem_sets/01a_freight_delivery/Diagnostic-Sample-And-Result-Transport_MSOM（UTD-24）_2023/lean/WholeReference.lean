import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  clinics : Nat -- in addition to the hub
  followingDays : Nat
abbrev Source (p : Parameter) := Fin (p.clinics+1)
abbrev V (p : Parameter) := Fin (p.clinics+2)
abbrev T (p : Parameter) := Fin (p.followingDays+1)
abbrev Stage := Fin 7
abbrev Flow := Fin 8
private def lab (p : Parameter) : V p := Fin.last (p.clinics+1)
private def processPrev (a : Fin 3) : Stage := ⟨2*a.val+1,by omega⟩
private def shipPrev (a : Fin 4) : Stage := ⟨2*a.val,by omega⟩
structure Input (p : Parameter) where
  distance : V p → V p → ℝ
  couriers : T p → Nat
  stops : T p → Nat
  routeLimit : T p → ℝ
  budget : ℝ
  firstWeekBudget : ℝ
  arrivals : Source p → T p → ℝ
  initial : Source p → Stage → ℝ
  terminalRate : Stage → ℝ
  alpha : Fin 3 → T p → T p → ℝ
  historical : Source p → Fin 3 → T p → ℝ
  bigM : ℝ
structure Plan (p : Parameter) where
  arc : T p → V p → V p → Bool
  visited : T p → V p → Bool
  rank : T p → V p → ℝ
  routeDistance : T p → V p → ℝ
  totalDistance : T p → ℝ
  stock : Source p → Stage → T p → ℝ
  flow : Source p → Flow → T p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def inside {p : Parameter} (d : Input p) (t : T p) (i : V p) : Prop :=
  i = 0 ∨ 2 * d.distance 0 i ≤ d.routeLimit t
private def morning {p : Parameter} (d : Input p) (x : Plan p) (i : Source p) (k : Stage) (t : T p) : ℝ :=
  if t.val = 0 then d.initial i k else
    x.stock i k ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ t, 1 ≤ d.stops t) ∧ (∀ i, d.distance i i = 0) ∧
    (∀ i j, 0 ≤ d.distance i j ∧ d.distance i j = d.distance j i ∧
      d.distance i j ≤ d.distance i 0 + d.distance 0 j) ∧
    (∀ k, 0 ≤ d.terminalRate k) ∧ (∀ i k, 0 ≤ d.initial i k) ∧ (∀ i t, 0 ≤ d.arrivals i t) ∧
    (∀ i, (∑ k, d.initial i k) + (∑ t, d.arrivals i t) ≤ d.bigM) ∧
    (∀ a s t, 0 ≤ d.alpha a s t ∧ d.alpha a s t ≤ 1 ∧ (t < s → d.alpha a s t = 0)) ∧
    (∀ a s, (∑ t, d.alpha a s t) ≤ 1) ∧ (∀ i a t, 0 ≤ d.historical i a t) ∧
    (∀ i a, (∑ t, d.historical i a t) ≤ d.initial i (processPrev a))
  feasible := fun d x =>
    (∀ t i, x.arc t i i = false ∧ (¬ inside d t i → x.visited t i = false ∧
      ∀ j, x.arc t i j = false ∧ x.arc t j i = false)) ∧
    (∀ t, 0 ≤ x.totalDistance t ∧ x.totalDistance t = ∑ i, ∑ j, d.distance i j * bit (x.arc t i j)) ∧
    (∑ t, x.totalDistance t) ≤ d.budget ∧
    (∑ t : T p, if t.val < 7 then x.totalDistance t else 0) ≤ d.firstWeekBudget ∧
    (∀ t, (∑ j, bit (x.arc t 0 j)) = (∑ j, bit (x.arc t j 0)) ∧
      (∑ j, bit (x.arc t 0 j)) ≤ (d.couriers t : ℝ) ∧
      (x.visited t 0 = true ↔ ∃ j, x.arc t 0 j = true)) ∧
    (∀ t i, i ≠ 0 → (∑ j, bit (x.arc t i j)) = bit (x.visited t i) ∧
      (∑ j, bit (x.arc t j i)) = bit (x.visited t i)) ∧
    (∀ t (i : Source p), i ≠ 0 → x.arc t i.castSucc (lab p) = false ∧ x.arc t (lab p) i.castSucc = false) ∧
    (∀ t i, (i = 0 ∨ ¬ inside d t i) → x.rank t i = 0 ∧ x.routeDistance t i = 0) ∧
    (∀ t i, i ≠ 0 → inside d t i → 0 ≤ x.rank t i ∧ x.rank t i ≤ (d.stops t : ℝ)-1 ∧
      d.distance i 0 ≤ x.routeDistance t i ∧ x.routeDistance t i ≤ d.routeLimit t - d.distance 0 i) ∧
    (∀ t i j, i ≠ 0 → j ≠ 0 → i ≠ j → inside d t i → inside d t j →
      1 - (d.stops t : ℝ)*(1-bit (x.arc t i j)) ≤ x.rank t j - x.rank t i ∧
      d.distance i j - d.routeLimit t*(1-bit (x.arc t i j)) ≤ x.routeDistance t j - x.routeDistance t i) ∧
    (∀ i t, x.flow i 0 t = d.arrivals i t) ∧
    (∀ i (a : Fin 4) t,
      let k := shipPrev a
      let z := bit (x.visited t (if a.val = 0 ∨ a.val = 3 then i.castSucc else lab p))
      x.flow i k.succ t ≤ d.bigM*z ∧ x.flow i k.succ t ≤ morning d x i k t ∧
      morning d x i k t - d.bigM*(1-z) ≤ x.flow i k.succ t) ∧
    (∀ i (a : Fin 3) t, x.flow i (processPrev a).succ t = d.historical i a t +
      ∑ u, if u ≤ t then d.alpha a u t * x.flow i (processPrev a).castSucc u else 0) ∧
    (∀ i k t, 0 ≤ x.stock i k t ∧ x.stock i k t = morning d x i k t + x.flow i k.castSucc t - x.flow i k.succ t) ∧
    (∀ i k t, 0 ≤ x.flow i k t)
  observe := fun _ x => x
  value := fun d x => (∑ t, ∑ i, ∑ k, x.stock i k t) / ((p.followingDays : ℝ)+1) +
    ∑ i, ∑ k, d.terminalRate k * x.stock i k (Fin.last _)
  sense := .min
end
end WholeReference
