import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
-- Audited reusable declarations from the r19 local typed submission.

namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge



namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  groups : Nat
  drones : Nat
  roadInterior : Nat
  customers : Nat

abbrev Group (p : Parameter) := Fin p.groups
abbrev Drone (p : Parameter) := Fin p.drones
abbrev Road (p : Parameter) := Fin (p.roadInterior+2)
abbrev Customer (p : Parameter) := Fin p.customers
abbrev Node (p : Parameter) := Sum (Road p) (Customer p)
def depot (p : Parameter) : Road p := 0
def terminal (p : Parameter) : Road p := Fin.last (p.roadInterior+1)

structure Input (p : Parameter) where
  roadArc : Road p → Road p → Bool
  launch : Road p → Customer p → Bool
  land : Customer p → Road p → Bool
  roadTime : Road p → Road p → ℝ
  airTime : Road p → Customer p → ℝ
  activationCost : ℝ
  drivingCost : ℝ
  flyingCost : ℝ
  waitingCost : ℝ
  demand : Customer p → ℝ
  capacity : ℝ
  due : Customer p → ℝ
  bigM : ℝ

structure Route (p : Parameter) where
  truck : Road p → Road p → Bool
  drone : Drone p → Node p → Node p → Bool
  active : Bool
  clock : Node p → ℝ
  truckOrder : Node p → Nat
  droneOrder : Drone p → Node p → Nat
  late : Customer p → ℝ
  early : Customer p → ℝ

abbrev Plan (p : Parameter) := Group p → Route p
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def airArc {p : Parameter} (d : Input p) : Node p → Node p → Bool
  | .inl i, .inl j => d.roadArc i j
  | .inl i, .inr c => d.launch i c
  | .inr c, .inl j => d.land c j
  | .inr _, .inr _ => false

def served {p : Parameter} (r : Route p) (u : Drone p) (c : Customer p) : ℝ :=
  ∑ i : Road p, bit (r.drone u (.inl i) (.inr c))

def legal {p : Parameter} (d : Input p) : Prop :=
  0 ≤ d.activationCost ∧ 0 ≤ d.drivingCost ∧ 0 ≤ d.flyingCost ∧ 0 ≤ d.waitingCost ∧
  d.roadArc (depot p) (terminal p) = true ∧ d.roadTime (depot p) (terminal p) = 0 ∧
  (∀ i, d.roadArc i i = false ∧ d.roadArc i (depot p) = false ∧ d.roadArc (terminal p) i = false) ∧
  (∀ c, d.launch (terminal p) c = false ∧ d.land c (depot p) = false)

def routeOk {p : Parameter} (d : Input p) (r : Route p) : Prop :=
  let o := depot p
  let e := terminal p
  let roadCount : ℝ := p.roadInterior+2
  let total : ℝ := roadCount+p.customers
  (∀ i j, r.truck i j = true → d.roadArc i j = true) ∧
  (∀ u i j, r.drone u i j = true → airArc d i j = true) ∧
  (∑ j, bit (r.truck o j)) = 1 ∧ (∑ i, bit (r.truck i e)) = 1 ∧
  (∀ j, j ≠ o → j ≠ e → (∑ i, bit (r.truck i j)) = (∑ i, bit (r.truck j i)) ∧ (∑ i, bit (r.truck j i)) ≤ 1) ∧
  (∀ u, (∑ j, bit (r.drone u (.inl o) j)) = 1 ∧ (∑ i, bit (r.drone u i (.inl e))) = 1) ∧
  (∀ u j, j ≠ .inl o → j ≠ .inl e → (∑ i, bit (r.drone u i j)) = (∑ i, bit (r.drone u j i)) ∧
    (∑ i, bit (r.drone u j i)) ≤ 1) ∧
  (∀ i u, (∑ c : Customer p, bit (r.drone u (.inl i) (.inr c))) ≤ 1 ∧
    (∑ c : Customer p, bit (r.drone u (.inr c) (.inl i))) ≤ 1) ∧
  (∀ n, 0 ≤ r.clock n ∧ (r.truckOrder n : ℝ) ≤ roadCount ∧ ∀ u, (r.droneOrder u n : ℝ) ≤ total) ∧
  r.clock (.inl o) = 0 ∧
  (∀ i j, d.roadArc i j = true →
    r.clock (.inl i) + d.roadTime i j - d.bigM*(1-bit (r.truck i j)) ≤ r.clock (.inl j) ∧
    (r.truckOrder (.inl i) - r.truckOrder (.inl j) : ℝ) ≤ roadCount*(1-bit (r.truck i j))-1 ∧
    ∀ u, let used := bit (r.drone u (.inl i) (.inl j))
         used ≤ bit (r.truck i j) ∧ r.clock (.inl i) + d.roadTime i j - d.bigM*(1-used) ≤ r.clock (.inl j)) ∧
  (∀ i c u, d.launch i c = true →
    let used := bit (r.drone u (.inl i) (.inr c))
    used ≤ (∑ j, bit (r.truck i j)) ∧ r.clock (.inl i) + d.airTime i c - d.bigM*(1-used) ≤ r.clock (.inr c)) ∧
  (∀ c j u, d.land c j = true →
    let used := bit (r.drone u (.inr c) (.inl j))
    used ≤ (∑ i, bit (r.truck i j)) ∧ r.clock (.inr c) + d.airTime j c - d.bigM*(1-used) ≤ r.clock (.inl j)) ∧
  (∀ i j c u, d.launch i c = true → d.land c j = true →
    r.clock (.inl i) - d.bigM*(2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)) ∧
  (∀ u i j, airArc d i j = true → (r.droneOrder u i - r.droneOrder u j : ℝ) ≤
    total*(1-bit (r.drone u i j))-1) ∧
  (∑ c, ∑ u, d.demand c * served r u c) ≤ d.capacity ∧ bit (r.truck o e) = 1-bit r.active ∧
  (∀ c u, served r u c ≤ bit r.active) ∧
  (∀ c, 0 ≤ r.late c ∧ 0 ≤ r.early c ∧ r.clock (.inr c) - d.due c*(∑ u, served r u c) = r.late c-r.early c)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := fun d x => (∀ k, routeOk d (x k)) ∧
    ∀ c, (∑ k, ∑ u, served (x k) u c) = 1 ∧
      (∑ k, ∑ u, ∑ j : Road p, bit ((x k).drone u (.inr c) (.inl j))) = 1
  observe := fun _ x => x
  value := fun d x => ∑ k, (d.activationCost * bit (x k).active +
    (∑ i, ∑ j, d.drivingCost * d.roadTime i j * bit ((x k).truck i j)) +
    (∑ i, ∑ c, ∑ u, d.flyingCost*d.airTime i c *
      (bit ((x k).drone u (.inl i) (.inr c)) + bit ((x k).drone u (.inr c) (.inl i)))) +
    ∑ c, d.waitingCost * (x k).late c)
  sense := .min

end
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x => ((∀ v3 : (Fin (WholeReference.Parameter.groups p)), (∀ v7 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v13 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((((WholeReference.Route.truck (x v3)) v7 v13) = (true)) → (((WholeReference.Input.roadArc d) v7 v13) = (true)))))) ∧ (∀ v36 : (Fin (WholeReference.Parameter.groups p)), (∀ v40 : (Fin (WholeReference.Parameter.drones p)), (∀ v44 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (∀ v54 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), ((((WholeReference.Route.drone (x v36)) v40 v44 v54) = (true)) → ((∃ v76 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∃ v82 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((v44 = (Sum.inl (v76 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (v54 = (Sum.inl (v82 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (((WholeReference.Input.roadArc d) v76 v82) = (true))))) ∨ (∃ v116 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∃ v122 : (Fin (WholeReference.Parameter.customers p)), ((((v44 = (Sum.inl (v116 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (v54 = (Sum.inr v122))) ∧ (((WholeReference.Input.launch d) v116 v122) = (true))) ∨ (((v44 = (Sum.inr v122)) ∧ (v54 = (Sum.inl (v116 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))))) ∧ (((WholeReference.Input.land d) v122 v116) = (true)))))))))))) ∧ (∀ v173 : (Fin (WholeReference.Parameter.groups p)), (((∑ v179 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v173)) (0) v179) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = ((1) : (ℝ))) ∧ ((∑ v205 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v173)) v205 (Fin.last (Nat.succ (WholeReference.Parameter.roadInterior p)))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = ((1) : (ℝ))))) ∧ (∀ v233 : (Fin (WholeReference.Parameter.groups p)), (∀ v237 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((((Fin.val v237) ≠ (0)) ∧ (((Fin.val v237) + (1)) ≠ ((WholeReference.Parameter.roadInterior p) + (2)))) → (((∑ v260 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v233)) v237 v260) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = (∑ v282 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v233)) v282 v237) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))) ∧ ((∑ v305 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v233)) v237 v305) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ ((1) : (ℝ))))))) ∧ (∀ v330 : (Fin (WholeReference.Parameter.groups p)), (∀ v334 : (Fin (WholeReference.Parameter.drones p)), (((∑ v340 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (if (((WholeReference.Route.drone (x v330)) v334 (Sum.inl ((0) : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) v340) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = ((1) : (ℝ))) ∧ ((∑ v378 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (if (((WholeReference.Route.drone (x v330)) v334 v378 (Sum.inl ((Fin.last (Nat.succ (WholeReference.Parameter.roadInterior p))) : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = ((1) : (ℝ)))))) ∧ (∀ v418 : (Fin (WholeReference.Parameter.groups p)), (∀ v422 : (Fin (WholeReference.Parameter.drones p)), (∀ v426 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (((v426 ≠ (Sum.inl ((0) : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (v426 ≠ (Sum.inl ((Fin.last (Nat.succ (WholeReference.Parameter.roadInterior p))) : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))))) → (((∑ v463 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (if (((WholeReference.Route.drone (x v418)) v422 v426 v463) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ ((1) : (ℝ))) ∧ ((∑ v494 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (if (((WholeReference.Route.drone (x v418)) v422 v426 v494) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) = (∑ v521 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (if (((WholeReference.Route.drone (x v418)) v422 v521 v426) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))))) ∧ (∀ v548 : (Fin (WholeReference.Parameter.customers p)), (((∑ v554 : (Fin (WholeReference.Parameter.groups p)), (∑ v558 : (Fin (WholeReference.Parameter.drones p)), (∑ v562 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.drone (x v554)) v558 (Sum.inl (v562 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v548)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))) = ((1) : (ℝ))) ∧ ((∑ v597 : (Fin (WholeReference.Parameter.groups p)), (∑ v601 : (Fin (WholeReference.Parameter.drones p)), (∑ v605 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.drone (x v597)) v601 (Sum.inr v548) (Sum.inl (v605 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))) = ((1) : (ℝ))))) ∧ (∀ v639 : (Fin (WholeReference.Parameter.groups p)), (∀ v643 : (Fin (WholeReference.Parameter.drones p)), (∀ v647 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v653 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((((WholeReference.Route.drone (x v639)) v643 (Sum.inl (v647 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inl (v653 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) → (((WholeReference.Route.truck (x v639)) v647 v653) = (true))))))) ∧ (∀ v693 : (Fin (WholeReference.Parameter.groups p)), (∀ v697 : (Fin (WholeReference.Parameter.drones p)), (∀ v701 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (((∑ v709 : (Fin (WholeReference.Parameter.customers p)), (if (((WholeReference.Route.drone (x v693)) v697 (Sum.inl (v701 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v709)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ (∑ v738 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v693)) v701 v738) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))) ∧ ((∑ v761 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v693)) v701 v761) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ ((1) : (ℝ))) ∧ ((∑ v787 : (Fin (WholeReference.Parameter.customers p)), (if (((WholeReference.Route.drone (x v693)) v697 (Sum.inr v787) (Sum.inl (v701 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ (∑ v816 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v693)) v816 v701) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))) ∧ ((∑ v839 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.truck (x v693)) v839 v701) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ ((1) : (ℝ))))))) ∧ (∀ v864 : (Fin (WholeReference.Parameter.groups p)), ((∑ v869 : (Fin (WholeReference.Parameter.customers p)), (((WholeReference.Input.demand d) v869) * (∑ v878 : (Fin (WholeReference.Parameter.drones p)), (∑ v882 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.drone (x v864)) v878 (Sum.inl (v882 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v869)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))))) ≤ (WholeReference.Input.capacity d))) ∧ (∀ v915 : (Fin (WholeReference.Parameter.groups p)), (((WholeReference.Route.truck (x v915)) (0) (Fin.last (Nat.succ (WholeReference.Parameter.roadInterior p)))) ≠ (WholeReference.Route.active (x v915)))) ∧ (∀ v934 : (Fin (WholeReference.Parameter.groups p)), (∀ v938 : (Fin (WholeReference.Parameter.drones p)), (∀ v942 : (Fin (WholeReference.Parameter.customers p)), ((∑ v947 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.drone (x v934)) v938 (Sum.inl (v947 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v942)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) ≤ (if ((WholeReference.Route.active (x v934)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))))) ∧ (∀ v991 : (Fin (WholeReference.Parameter.groups p)), (∀ v995 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), ((((WholeReference.Route.clock (x v991)) (Sum.inl ((0) : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = ((0) : (ℝ))) ∧ (((WholeReference.Route.clock (x v991)) v995) ≥ ((0) : (ℝ)))))) ∧ (∀ v1033 : (Fin (WholeReference.Parameter.groups p)), (∀ v1037 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1043 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((((WholeReference.Input.roadArc d) v1037 v1043) = (true)) → (((WholeReference.Route.clock (x v1033)) (Sum.inl (v1043 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ≥ ((((WholeReference.Route.clock (x v1033)) (Sum.inl (v1037 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) + ((WholeReference.Input.roadTime d) v1037 v1043)) - ((WholeReference.Input.bigM d) * (((1) : (ℝ)) - (if (((WholeReference.Route.truck (x v1033)) v1037 v1043) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))))))))) ∧ (∀ v1114 : (Fin (WholeReference.Parameter.groups p)), (∀ v1118 : (Fin (WholeReference.Parameter.drones p)), (∀ v1122 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1128 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((((WholeReference.Input.roadArc d) v1122 v1128) = (true)) → (((WholeReference.Route.clock (x v1114)) (Sum.inl (v1128 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ≥ ((((WholeReference.Route.clock (x v1114)) (Sum.inl (v1122 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) + ((WholeReference.Input.roadTime d) v1122 v1128)) - ((WholeReference.Input.bigM d) * (((1) : (ℝ)) - (if (((WholeReference.Route.drone (x v1114)) v1118 (Sum.inl (v1122 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inl (v1128 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))))))) ∧ (∀ v1214 : (Fin (WholeReference.Parameter.groups p)), (∀ v1218 : (Fin (WholeReference.Parameter.drones p)), (∀ v1222 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1228 : (Fin (WholeReference.Parameter.customers p)), ((((WholeReference.Input.launch d) v1222 v1228) = (true)) → (((WholeReference.Route.clock (x v1214)) (Sum.inr v1228)) ≥ ((((WholeReference.Route.clock (x v1214)) (Sum.inl (v1222 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) + ((WholeReference.Input.airTime d) v1222 v1228)) - ((WholeReference.Input.bigM d) * (((1) : (ℝ)) - (if (((WholeReference.Route.drone (x v1214)) v1218 (Sum.inl (v1222 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v1228)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))))))) ∧ (∀ v1300 : (Fin (WholeReference.Parameter.groups p)), (∀ v1304 : (Fin (WholeReference.Parameter.drones p)), (∀ v1308 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1314 : (Fin (WholeReference.Parameter.customers p)), ((((WholeReference.Input.land d) v1314 v1308) = (true)) → (((WholeReference.Route.clock (x v1300)) (Sum.inl (v1308 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ≥ ((((WholeReference.Route.clock (x v1300)) (Sum.inr v1314)) + ((WholeReference.Input.airTime d) v1308 v1314)) - ((WholeReference.Input.bigM d) * (((1) : (ℝ)) - (if (((WholeReference.Route.drone (x v1300)) v1304 (Sum.inr v1314) (Sum.inl (v1308 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))))))) ∧ (∀ v1386 : (Fin (WholeReference.Parameter.groups p)), (∀ v1390 : (Fin (WholeReference.Parameter.drones p)), (∀ v1394 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1400 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1406 : (Fin (WholeReference.Parameter.customers p)), (((WholeReference.Route.clock (x v1386)) (Sum.inl (v1400 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ≥ (((WholeReference.Route.clock (x v1386)) (Sum.inl (v1394 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) - ((WholeReference.Input.bigM d) * ((((2) : (ℝ)) - (if (((WholeReference.Route.drone (x v1386)) v1390 (Sum.inl (v1394 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v1406)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) - (if (((WholeReference.Route.drone (x v1386)) v1390 (Sum.inr v1406) (Sum.inl (v1400 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))))))) ∧ (∀ v1496 : (Fin (WholeReference.Parameter.groups p)), (∀ v1500 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∀ v1506 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((((WholeReference.Route.truckOrder (x v1496)) (Sum.inl (v1500 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ≤ ((WholeReference.Parameter.roadInterior p) + (2))) ∧ ((((WholeReference.Input.roadArc d) v1500 v1506) = (true)) → (((↑(((WholeReference.Route.truckOrder (x v1496)) (Sum.inl (v1500 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))))) : (ℝ)) - (↑(((WholeReference.Route.truckOrder (x v1496)) (Sum.inl (v1506 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))))) : (ℝ))) ≤ (((↑(((WholeReference.Parameter.roadInterior p) + (2))) : (ℝ)) * (((1) : (ℝ)) - (if (((WholeReference.Route.truck (x v1496)) v1500 v1506) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))) - ((1) : (ℝ))))))))) ∧ (∀ v1602 : (Fin (WholeReference.Parameter.groups p)), (∀ v1606 : (Fin (WholeReference.Parameter.drones p)), (∀ v1610 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), (∀ v1620 : ((Fin ((WholeReference.Parameter.roadInterior p) + (2))) ⊕ (Fin (WholeReference.Parameter.customers p))), ((((WholeReference.Route.droneOrder (x v1602)) v1606 v1610) ≤ (((WholeReference.Parameter.roadInterior p) + (2)) + (WholeReference.Parameter.customers p))) ∧ (((∃ v1648 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∃ v1654 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), ((v1610 = (Sum.inl (v1648 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (v1620 = (Sum.inl (v1654 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (((WholeReference.Input.roadArc d) v1648 v1654) = (true))))) ∨ (∃ v1688 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∃ v1694 : (Fin (WholeReference.Parameter.customers p)), ((((v1610 = (Sum.inl (v1688 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) ∧ (v1620 = (Sum.inr v1694))) ∧ (((WholeReference.Input.launch d) v1688 v1694) = (true))) ∨ (((v1610 = (Sum.inr v1694)) ∧ (v1620 = (Sum.inl (v1688 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))))) ∧ (((WholeReference.Input.land d) v1694 v1688) = (true))))))) → (((↑(((WholeReference.Route.droneOrder (x v1602)) v1606 v1610)) : (ℝ)) - (↑(((WholeReference.Route.droneOrder (x v1602)) v1606 v1620)) : (ℝ))) ≤ (((↑((((WholeReference.Parameter.roadInterior p) + (2)) + (WholeReference.Parameter.customers p))) : (ℝ)) * (((1) : (ℝ)) - (if (((WholeReference.Route.drone (x v1602)) v1606 v1610 v1620) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))) - ((1) : (ℝ)))))))))) ∧ (∀ v1800 : (Fin (WholeReference.Parameter.groups p)), (∀ v1804 : (Fin (WholeReference.Parameter.customers p)), ((((WholeReference.Route.late (x v1800)) v1804) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Route.early (x v1800)) v1804) ≥ ((0) : (ℝ))) ∧ ((((WholeReference.Route.clock (x v1800)) (Sum.inr v1804)) - (((WholeReference.Input.due d) v1804) * (∑ v1843 : (Fin (WholeReference.Parameter.drones p)), (∑ v1847 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (if (((WholeReference.Route.drone (x v1800)) v1843 (Sum.inl (v1847 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v1804)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))))) = (((WholeReference.Route.late (x v1800)) v1804) - ((WholeReference.Route.early (x v1800)) v1804)))))))
  observe := fun d x => x
  value := fun d x => (∑ v1892 : (Fin (WholeReference.Parameter.groups p)), (((((WholeReference.Input.activationCost d) * (if ((WholeReference.Route.active (x v1892)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) + ((WholeReference.Input.drivingCost d) * (∑ v1918 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∑ v1924 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (((WholeReference.Input.roadTime d) v1918 v1924) * (if (((WholeReference.Route.truck (x v1892)) v1918 v1924) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))) + ((WholeReference.Input.flyingCost d) * (∑ v1955 : (Fin (WholeReference.Parameter.drones p)), (∑ v1959 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))), (∑ v1965 : (Fin (WholeReference.Parameter.customers p)), (((WholeReference.Input.airTime d) v1959 v1965) * ((if (((WholeReference.Route.drone (x v1892)) v1955 (Sum.inl (v1959 : (Fin ((WholeReference.Parameter.roadInterior p) + (2))))) (Sum.inr v1965)) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))) + (if (((WholeReference.Route.drone (x v1892)) v1955 (Sum.inr v1965) (Sum.inl (v1959 : (Fin ((WholeReference.Parameter.roadInterior p) + (2)))))) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))))))))) + ((WholeReference.Input.waitingCost d) * (∑ v2029 : (Fin (WholeReference.Parameter.customers p)), ((WholeReference.Route.late (x v1892)) v2029)))))
  sense := ModelJudge.Sense.min
end

-- pairedTime, outTime, backTime. Reduction for every road pair, not just
-- declared air arcs. In the absent cases the exact unused slack is retained.
namespace PairAudit
open WholeReference
noncomputable section
variable {p : Parameter}
def full (d : Input p) (r : Route p) :=
  ∀ i j c u, r.clock (.inl i) - d.bigM *
    (2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)
def gaps (d : Input p) (r : Route p) :=
  ∀ i j c u, (d.launch i c = false ∨ d.land c j = false) →
    r.clock (.inl i)-r.clock (.inl j) ≤
      if r.drone u (.inl i) (.inr c) || r.drone u (.inr c) (.inl j)
      then d.bigM else 2*d.bigM
theorem exactGaps (d : Input p) (r : Route p) (h : routeOk d r) : full d r ↔ gaps d r := by
  have miss (i j c u) (ho : d.launch i c = false ∨ d.land c j = false) :
      r.drone u (.inl i) (.inr c) = false ∨ r.drone u (.inr c) (.inl j) = false := by
    rcases ho with hl|hr
    · left
      cases he : r.drone u (.inl i) (.inr c)
      · rfl
      · have hh : d.launch i c = true := h.2.1 u _ _ he
        simp [hl] at hh
    · right
      cases he : r.drone u (.inr c) (.inl j)
      · rfl
      · have hh : d.land c j = true := h.2.1 u _ _ he
        simp [hr] at hh
  constructor
  · intro H i j c u ho
    have hb := H i j c u
    rcases miss i j c u ho with ha|ha
    · cases he : r.drone u (.inr c) (.inl j) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
    · cases he : r.drone u (.inl i) (.inr c) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
  · intro H i j c u
    by_cases ho : d.launch i c = false ∨ d.land c j = false
    · have hb := H i j c u ho
      rcases miss i j c u ho with ha|ha
      · cases he : r.drone u (.inr c) (.inl j) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
      · cases he : r.drone u (.inl i) (.inr c) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
    · have hl : d.launch i c = true := by
        cases hL : d.launch i c with
        | true => rfl
        | false => exact False.elim (ho (Or.inl hL))
      have hr : d.land c j = true := by
        cases hR : d.land c j with
        | true => rfl
        | false => exact False.elim (ho (Or.inr hR))
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j c u hl hr
-- A spread bound suffices on the raw clock vector.
theorem spread (d : Input p) (r : Route p) (h : routeOk d r) (hm : 0 ≤ d.bigM)
    (bound : ∀ i j, r.clock (.inl i) - r.clock (.inl j) ≤ d.bigM) : full d r := by
  apply (exactGaps d r h).mpr
  intro i j c u _
  split
  · exact bound i j
  · linarith [bound i j]
#print axioms exactGaps
#print axioms spread
end
end PairAudit
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 7800000
namespace Carrier
variable {p : GParam} (d : GInput p) (r : Route p) (x : GPlan p)
def pair := ∀ i j c u,
    r.clock (.inl i) - d.bigM*(2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)
def canon (x : GPlan p) : GPlan p := fun k =>
  {x k with truckOrder := Sum.elim (fun i => (x k).truckOrder (.inl i)) (fun _ => 0)}
theorem air (a b : Node p) : ((∃ i j : Road p,a=.inl i ∧ b=.inl j ∧ d.roadArc i j=true) ∨
    ∃ (i : Road p) (c : Customer p),((a=.inl i ∧ b=.inr c) ∧ d.launch i c=true) ∨
    ((a=.inr c ∧ b=.inl i) ∧ d.land c i=true)) ↔ airArc d a b = true := by
  cases a <;> cases b <;> simp [airArc,and_assoc]
theorem nt (j : Road p) : (j.val≠0 ∧ j.val+1≠p.roadInterior+2) ↔ (j≠depot p ∧ j≠terminal p) := by
  simp only [depot,terminal,Ne,Fin.ext_iff,Fin.val_last,Fin.val_zero];omega
theorem ineq (a b : Bool) : bit a ≤ bit b ↔ (a=true → b=true) := by cases a <;> cases b <;> norm_num [bit]
theorem act (a b : Bool) : bit a = 1-bit b ↔ a ≠ b := by cases a <;> cases b <;> norm_num [bit]
theorem sumBit {I : Type} [Fintype I] (a : I → Bool) {u : ℝ} (hu : 0 ≤ u)
    (one : (∑ i,bit (a i)) ≤ 1) (e : ∀ i,a i=true → bit (a i) ≤ u) : (∑ i,bit (a i)) ≤ u := by
  by_cases h : ∃ i,a i=true
  · obtain ⟨i,h⟩ := h
    exact one.trans (by simpa [bit,h] using e i h)
  · have no : ∀ i, a i ≠ true := fun i q => h ⟨i,q⟩
    simpa [bit,no] using hu
theorem small {I : Type} [Fintype I] (a : I → Bool) (i : I) : bit (a i) ≤ ∑ j,bit (a j) :=
  Finset.single_le_sum (f:=fun j => bit (a j)) (by intro j _;dsimp only [bit];split <;> norm_num) (Finset.mem_univ i)
theorem non {I : Type} [Fintype I] (a : I → Bool) : 0 ≤ ∑ j,bit (a j) :=
  Finset.sum_nonneg (by intro j _;dsimp only [bit];split <;> norm_num)
theorem direction (hd : legal d) (h : routeOk d r) (i : Road p) :
    (∑ j, bit (r.truck i j)) ≤ 1 ∧ (∑ j, bit (r.truck j i)) ≤ 1 := by
  obtain ⟨a,_,o,e,b,_⟩ := h
  have stop := hd.2.2.2.2.2.2.1
  by_cases io : i=depot p
  · subst i
    have no (j) : r.truck j (depot p) ≠ true := fun z => by
      have w := a _ _ z;rw [(stop j).2.1] at w;contradiction
    exact ⟨o.le,by simp [bit,no]⟩
  by_cases ie : i=terminal p
  · subst i
    have no (j) : r.truck (terminal p) j ≠ true := fun z => by
      have w := a _ _ z;rw [(stop j).2.2] at w;contradiction
    exact ⟨by simp [bit,no],e.le⟩
  exact ⟨(b i io ie).2,(b i io ie).1.le.trans (b i io ie).2⟩
theorem cap : (∑ c,∑ u,d.demand c * served r u c) = ∑ c,d.demand c * ∑ u,served r u c := by
  simp only [Finset.mul_sum]
theorem forward (hd : legal d) (h : (gold p).feasible d x) (q : ∀ k,pair d (x k)) :
    (submitted p).feasible d x := by
  dsimp only [submitted]
  simp only [nt,Nat.cast_add,Nat.cast_ofNat]
  have g := h.1
  have tm := fun k => (g k).2.2.2.2.2.2.2.2.2.2.1
  have la := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.1
  have ld := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.1
  have ord := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have uc := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have bo := fun k => (g k).2.2.2.2.2.2.2.2.1
  refine ⟨fun k => (g k).1,fun k u i j e => (air d i j).mpr ((g k).2.1 u i j e),fun k => ⟨(g k).2.2.1,(g k).2.2.2.1⟩,
    ?_,fun k => (g k).2.2.2.2.2.1,?_,h.2,?_,?_,?_,fun k => (act _ _).mp (uc k).2.1,
    fun k u c => (uc k).2.2.1 c u,fun k i => ⟨(g k).2.2.2.2.2.2.2.2.2.1,(bo k i).1⟩,
    fun k i j e => (tm k i j e).1, fun k u i j e => ((tm k i j e).2.2 u).2,
    fun k u i c e => (la k i c u e).2,fun k u j c e => (ld k c j u e).2,fun k u i j c => q k i j c u,
    ?_,?_,fun k => (uc k).2.2.2⟩
  · intro k j v
    have a := (g k).2.2.2.2.1 j v.1 v.2
    exact ⟨a.1.symm,a.2⟩
  · intro k u j v
    have a := (g k).2.2.2.2.2.2.1 u j v.1 v.2
    exact ⟨a.2,a.1.symm⟩
  · intro k u i j e
    have a := (g k).2.1 _ _ _ e
    exact (ineq _ _).mp ((tm k i j a).2.2 u).1 e
  · intro k u i
    have a := (g k).2.2.2.2.2.2.2.1 i u
    have b := direction d _ hd (g k) i
    refine ⟨?_,b.1,?_,b.2⟩
    · exact sumBit (fun c => (x k).drone u (.inl i) (.inr c)) (non _) a.1
        (fun c e => (la k i c u ((g k).2.1 _ _ _ e)).1)
    · exact sumBit (fun c => (x k).drone u (.inr c) (.inl i)) (non _) a.2
        (fun c e => (ld k c i u ((g k).2.1 _ _ _ e)).1)
  · intro k;have a := (uc k).1;rw [cap] at a;exact a
  · intro k i j
    exact ⟨by exact_mod_cast (bo k (.inl i)).2.1,fun e => (tm k i j e).2.1⟩
  · intro k u i j
    exact ⟨by exact_mod_cast (bo k i).2.2 u,fun e => ord k u i j ((air d i j).mp e)⟩


theorem reverse (h : (submitted p).feasible d x) :
    (gold p).feasible d (canon x) ∧ ∀ k,pair d (canon x k) := by
  dsimp only [submitted] at h
  simp only [nt,Nat.cast_add,Nat.cast_ofNat] at h
  obtain ⟨a,b,c,g,v,u,cus,ride,pairing,cp,ac,atc,clk,t1,t2,t3,t4,t5,od,dd,fee⟩ := h
  refine ⟨⟨?_,cus⟩,fun k i j c u => t5 k u i j c⟩
  intro k
  have r := x k
  refine ⟨a k,fun z i j e => (air d i j).mp (b k z i j e),(c k).1,(c k).2,?_,v k,?_,?_,?_,
    (clk k (.inl (depot p))).1,?_,?_,?_,fun i j c z _ _ => t5 k z i j c,
    fun z i j e => (dd k z i j).2 ((air d i j).mpr e),?_,(act _ _).mpr (ac k),fun c z => atc k z c,fee k⟩
  · intro i n m;exact ⟨(g k i ⟨n,m⟩).1.symm,(g k i ⟨n,m⟩).2⟩
  · intro z i n m;exact ⟨(u k z i ⟨n,m⟩).2.symm,(u k z i ⟨n,m⟩).1⟩
  · intro i z
    have w := pairing k z i
    exact ⟨w.1.trans w.2.1,w.2.2.1.trans w.2.2.2⟩
  · intro i
    refine ⟨(clk k i).2,?_,fun z => ?_⟩
    · cases i with
      | inl i =>
        change ((x k).truckOrder (.inl i) : ℝ) ≤ _
        exact_mod_cast (od k i i).1
      | inr c =>
        change ((0:ℕ):ℝ) ≤ _
        exact_mod_cast (Nat.zero_le (p.roadInterior+2))
    · change ((x k).droneOrder z i : ℝ) ≤ _
      exact_mod_cast (dd k z i i).1
  · intro i j e
    exact ⟨t1 k i j e,(od k i j).2 e,fun z => ⟨(ineq _ _).mpr (ride k z i j),t2 k z i j e⟩⟩
  · intro i c z e
    exact ⟨(small (fun m => (x k).drone z (.inl i) (.inr m)) c).trans (pairing k z i).1,t3 k z i c e⟩
  · intro c j z e
    exact ⟨(small (fun m => (x k).drone z (.inr m) (.inl j)) c).trans (pairing k z j).2.2.1,t4 k z j c e⟩
  · rw [cap];exact cp k
theorem cost : (submitted p).value d x = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model,bit]
  apply Finset.sum_congr rfl;intro k _
  simp only [Finset.mul_sum,mul_assoc]
  apply congrArg₂ (· + ·) _ rfl
  apply congrArg₂ (· + ·) rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
def withPairs (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with feasible := fun d x => (gold p).feasible d x ∧ ∀ k,pair d (x k),observe := fun _ x => canon x }
def view (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with observe := fun _ x => canon x }

-- Business choices are the same roads and flights for each named truck and
-- drone. No truck order is observed on an aerial-only customer vertex.
def dispatches (x : GPlan p) :=
  fun k => ((x k).active,(x k).truck,(x k).drone,(x k).clock,(x k).late,(x k).early)
theorem exactDispatch (hd : legal d) (v : ℝ) :
    (∃ y : GPlan p, (gold p).feasible d y ∧ (∀ k, PairAudit.full d (y k)) ∧
      dispatches y=dispatches x ∧ (gold p).value d y=v) ↔
    ∃ z : GPlan p, (submitted p).feasible d z ∧ dispatches z=dispatches x ∧
      (submitted p).value d z=v := by
  constructor
  · rintro ⟨y,hy,timing,seen,val⟩
    exact ⟨y,forward d y hd hy timing,seen,(cost d y).trans val⟩
  · rintro ⟨z,hz,seen,val⟩
    obtain ⟨hy,hp⟩ := reverse d z hz
    exact ⟨canon z,hy,hp,seen,(cost d z).symm.trans val⟩
#print axioms exactDispatch
end Carrier
end

namespace Depot26
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000
abbrev p : Parameter := ⟨1,1,1,1⟩
abbrev depart : Road p := 0
abbrev mid : Road p := 1
abbrev finalNode : Road p := ⟨2,by decide⟩
abbrev client : Customer p := 0
def instanceAt (M : ℝ) : Input p where
  roadArc i j := decide ((i.val=0 ∧ (j.val=1 ∨ j.val=2)) ∨ (i.val=1 ∧ j.val=2))
  launch i _ := decide (i.val = 0)
  land _ j := decide (j.val = 1)
  roadTime i j := if i.val=0 ∧ j.val=2 then 0 else 1
  airTime _ _ := 1
  activationCost := 1
  drivingCost := 1
  flyingCost := 1
  waitingCost := 1
  demand _ := 1
  capacity := 1
  due _ := 1
  bigM := M
def trip (M : ℝ) : Route p where
  truck i j := decide (i.val+1=j.val)
  drone _ i j := match i,j with
     | .inl a,.inr _ => decide (a.val=0)
     | .inr _,.inl b => decide (b.val=1)
     | .inl a,.inl b => decide (a.val=1 ∧ b.val=2)
     | _,_ => false
  active := true
  clock i := match i with
     | .inl a => if a.val=0 then 0 else if a.val=1 then 2 else M+3
     | .inr _ => 1
  truckOrder i := Sum.elim Fin.val (fun _ => 0) i
  droneOrder _ i := Sum.elim (fun a => if a.val=0 then 0 else a.val+1) (fun _ => 1) i
  late _ := 0
  early _ := 0

theorem sum3 (f : Road p → ℝ) : ∑ i, f i = f 0 + (f 1 + f ⟨2,by decide⟩) := by
  change (∑ i : Fin 3, f i) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  rfl
theorem sum1 (f : Fin 1 → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
theorem sum4 (f : Node p → ℝ) :
    ∑ i, f i = (f (.inl 0) + (f (.inl 1) + f (.inl ⟨2,by decide⟩))) + f (.inr 0) := by
  rw [Fintype.sum_sum_type,sum3,sum1]
theorem dataOK (M : ℝ) : legal (instanceAt M) := by
  refine ⟨by norm_num [instanceAt],by norm_num [instanceAt],by norm_num [instanceAt],
    by norm_num [instanceAt],rfl,rfl,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
  · intro c; fin_cases c <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]

theorem planOK (M : ℝ) (hm : 4 ≤ M) :
    (gold p).feasible (instanceAt M) (fun _ => trip M) := by
  constructor
  · intro k
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
    · intro u i j
      cases i with
      | inl i =>
        cases j with
        | inl j => fin_cases i <;> fin_cases j <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
        | inr c => fin_cases i <;> fin_cases c <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
      | inr c =>
        cases j with
        | inl j => fin_cases c <;> fin_cases j <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
        | inr b => simp [trip,airArc]
    · simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,Fin.ext_iff]
    · simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,terminal,Fin.ext_iff]
    · intro i
      fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fin.ext_iff]
    · intro u
      simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fintype.sum_sum_type,Fin.ext_iff]
    · intro u j
      cases j with
      | inl i => fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fintype.sum_sum_type,Fin.ext_iff]
      | inr c => fin_cases c <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fintype.sum_sum_type,Fin.ext_iff]
    · intro i u
      fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,Fin.ext_iff]
    · intro i
      cases i with
      | inl i => fin_cases i <;> norm_num [trip,p] <;> intros <;> linarith
      | inr c => norm_num [trip,p]
    · rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [trip,instanceAt,bit,p] <;> linarith
    · intro i c u
      fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,Fin.ext_iff]
    · intro c j u
      fin_cases j <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,Fin.ext_iff]
    · intro i j c u
      fin_cases i <;> fin_cases j <;> norm_num [trip,instanceAt,bit,p]
    · intro u i j
      cases i with
      | inl i =>
        cases j with
        | inl j => fin_cases i <;> fin_cases j <;> norm_num [airArc,trip,instanceAt,bit,p]
        | inr c => fin_cases i <;> norm_num [airArc,trip,instanceAt,bit,p]
      | inr c =>
        cases j with
        | inl j => fin_cases j <;> norm_num [airArc,trip,instanceAt,bit,p]
        | inr b => simp [airArc]
    · simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,served,Fin.ext_iff]
    · norm_num [trip,bit,p,depot,terminal]
    · intro c u
      simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,served,Fin.ext_iff]
    · intro c
      simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,served,Fin.ext_iff]
  · intro c
    simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,served,Fin.ext_iff]

-- All active travel totals are bounded by four. No arc may depart from
-- the returning copy of the depot, so its recorded clock may be delayed.
theorem depotSeparation (M : ℝ) (hm : 4 ≤ M) :
    legal (instanceAt M) ∧
    (gold p).feasible (instanceAt M) (fun _ => trip M) ∧
    ¬ ∃ z : GPlan p, (submitted p).feasible (instanceAt M) z ∧
          Carrier.dispatches z = Carrier.dispatches (fun _ => trip M) := by
  refine ⟨dataOK M,planOK M hm,?_⟩
  rintro ⟨z,hz,hc⟩
  have hx := congrFun hc (0 : Group p)
  have clk : (z 0).clock = (trip M).clock := congrArg (fun a => a.2.2.2.1) hx
  have fly : (z 0).drone = (trip M).drone := congrArg (fun a => a.2.2.1) hx
  have h := (Carrier.reverse (instanceAt M) z hz).2 0 finalNode mid client 0
  change (z 0).clock (.inl finalNode) - M*(2-bit ((z 0).drone 0 (.inl finalNode) (.inr client))-
     bit ((z 0).drone 0 (.inr client) (.inl mid))) ≤ (z 0).clock (.inl mid) at h
  rw [clk,fly] at h
  norm_num [trip,bit,finalNode,mid,p] at h <;> linarith
#print axioms dataOK
#print axioms planOK
#print axioms depotSeparation
end
end Depot26
