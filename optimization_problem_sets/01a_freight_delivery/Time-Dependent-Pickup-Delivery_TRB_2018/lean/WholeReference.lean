import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  requests : Nat
  vehicles : Nat
abbrev Req (p : Parameter) := Fin p.requests
inductive Site (p : Parameter) where
  | source | sink | pickup (request : Req p) | drop (request : Req p)
  deriving DecidableEq

structure Input (p : Parameter) where
  distance : Site p → Site p → ℝ
  early : Site p → ℝ
  late : Site p → ℝ
  service : Site p → ℝ
  quantity : Req p → ℝ
  profit : Req p → ℝ
  capacity : ℝ
  timeRate : ℝ
  fixedCost : ℝ
  changeTime : Fin 6 → ℝ
  speed : Fin 7 → ℝ

structure Route (p : Parameter) where
  stops : List (Site p × ℝ)
  returnTime : ℝ
abbrev Plan (p : Parameter) := Fin p.vehicles → Option (Route p)
abbrev Value (_ : Parameter) := ℝ

-- Integral from time zero, with the final speed extended indefinitely.
def distanceAt {p : Parameter} (d : Input p) (t : ℝ) :=
  d.speed 0*t + ∑ k : Fin 6,
    (d.speed k.succ - d.speed k.castSucc)*max (t-d.changeTime k) 0

-- A next service can wait. With strictly positive speed this inequality
-- is equivalent to arrival by the service start at the exact integrated travel time.
def link {p : Parameter} (d : Input p) (u v : Site p) (dep s : ℝ) :=
  u ≠ v ∧ dep ≤ s ∧ d.distance u v ≤ distanceAt d s - distanceAt d dep ∧ d.early v ≤ s ∧ s ≤ d.late v

def walk {p : Parameter} (d : Input p) (finish : ℝ) (prev : Site p) (dep load : ℝ)
    (seen aboard : Finset (Req p)) : List (Site p × ℝ) → Prop
  | [] => aboard = ∅ ∧ load = 0 ∧ link d prev .sink dep finish
  | (v,s) :: rest =>
    link d prev v dep s ∧
    match v with
    | .pickup j => j ∉ seen ∧ load + d.quantity j ≤ d.capacity ∧
      walk d finish v (s+d.service v) (load+d.quantity j) (insert j seen) (insert j aboard) rest
    | .drop j => j ∈ aboard ∧ 0 ≤ load - d.quantity j ∧
      walk d finish v (s+d.service v) (load-d.quantity j) seen (aboard.erase j) rest
    | .source | .sink => False

def legalRoute {p : Parameter} (d : Input p) (r : Route p) : Prop :=
  d.early .source ≤ -d.service .source ∧ -d.service .source ≤ d.late .source ∧
  walk d r.returnTime .source 0 0 ∅ ∅ r.stops

def served {p : Parameter} (r : Route p) (j : Req p) : Bool :=
  r.stops.any (fun s => decide (s.1 = .pickup j))

def countAt {p : Parameter} (x : Plan p) (j : Req p) : Nat :=
  ∑ k, match x k with
       | none => 0
       | some r => if served r j then 1 else 0

-- The full schedule includes waiting and the recorded return time. The
-- minimum-return route for a subset can suffice to optimize a nonnegative
-- time cost; it generally does not preserve every attainable plan/value pair.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ u v, 0 ≤ d.distance u v) ∧ (∀ u, 0 ≤ d.service u ∧ d.early u ≤ d.late u) ∧
    (∀ j, 0 ≤ d.quantity j) ∧ 0 ≤ d.capacity ∧ 0 ≤ d.timeRate ∧
    (∀ k, 0 < d.speed k) ∧ 0 < d.changeTime 0 ∧ ∀ i j, i < j → d.changeTime i < d.changeTime j
  feasible := fun d x => (∀ k r, x k = some r → legalRoute d r) ∧ ∀ j, countAt x j ≤ 1
  observe := fun _ x => x
  value := fun d x => (∑ j, d.profit j*(countAt x j : ℝ)) -
    ∑ k, match x k with
         | none => 0
         | some r => d.timeRate*r.returnTime + d.fixedCost
  sense := .max

end
end WholeReference
