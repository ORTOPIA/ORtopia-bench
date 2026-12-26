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
