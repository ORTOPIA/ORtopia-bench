import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace CompleteReliefEpigraph
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  sites : Nat
  items : Nat
  levels : Nat
  roads : Nat
abbrev I (p : Parameter) := Fin p.sites
abbrev T (p : Parameter) := Fin p.items
abbrev L (p : Parameter) := Fin p.levels
abbrev E (p : Parameter) := Fin p.roads
abbrev IL (p : Parameter) (A : Type) := I p → L p → A
abbrev TI (p : Parameter) (A : Type) := T p → I p → A
abbrev TIL (p : Parameter) (A : Type) := T p → I p → L p → A
abbrev EL (p : Parameter) (A : Type) := E p → L p → A
structure Support where
  lower : ℝ
  mean : ℝ
  upper : ℝ
def supported (r : Support) := 0 ≤ r.lower ∧ r.lower ≤ r.mean ∧ r.mean ≤ r.upper
def endpoint (r : Support) (b : Bool) := if b then r.upper else r.lower
def bit (b : Bool) : ℝ := if b then 1 else 0
structure Input (p : Parameter) where
  source : E p → I p
  target : E p → I p
  openCost : I p → ℝ
  space : I p → ℝ
  storing : T p → ℝ
  volume : T p → ℝ
  acquisition : T p → ℝ
  procurement : T p → ℝ
  holding : T p → ℝ
  shortage : T p → ℝ
  transport : T p → E p → ℝ
  nominal : E p → ℝ
  lowerOrigin : E p → ℝ
  lowerDest : E p → ℝ
  demand : TIL p Support
  supply : TIL p Support
  usability : IL p Support
  occurrence : IL p ℝ
  available : EL p Support
structure Plan (p : Parameter) where
  opens : I p → Bool
  stock : TI p ℝ
  demandRate : TIL p ℝ
  supplyRate : TIL p ℝ
  usageRate : IL p ℝ
  occurrenceRate : IL p ℝ
  roadRate : EL p ℝ
  allowance : ℝ
structure Scenario (p : Parameter) where
  hit : IL p Bool
  useUpper : IL p Bool
  demandUpper : TIL p Bool
  supplyUpper : TIL p Bool
  roadUpper : EL p Bool
  balance : TI p ℝ
  procurement : TI p ℝ
  origin : E p → ℝ
  destination : E p → ℝ
def roadLower {p : Parameter} (d : Input p) (e : E p) :=
  ((List.finRange p.items).map fun t => if 0<d.volume t then
    (d.transport t e-d.holding t-d.shortage t)/d.volume t else 0).foldl min 0
def supportOK {p : Parameter} (d : Input p) :=
  (∀ i, 0 ≤ d.openCost i ∧ 0 ≤ d.space i) ∧
  (∀ t, 0 ≤ d.volume t ∧ 0 ≤ d.storing t ∧ 0 ≤ d.acquisition t ∧ d.acquisition t < d.procurement t ∧
    0 ≤ d.holding t ∧ 0 ≤ d.shortage t) ∧
  (∀ e, 0 ≤ d.nominal e ∧ d.lowerOrigin e=roadLower d e ∧ d.lowerDest e=roadLower d e) ∧
  (∀ t e, 0 ≤ d.transport t e) ∧
  (∀ i l, supported (d.usability i l) ∧ 0 ≤ d.occurrence i l ∧ d.occurrence i l ≤ 1) ∧
  (∀ t i l, supported (d.demand t i l) ∧ supported (d.supply t i l)) ∧ ∀ e l, supported (d.available e l)
-- (C.3), including its lower/upper bounds, exactly fixes each product after
-- its binary selector has been fixed. The helper theorem checks both branches.
def productRows (b : Bool) (v z lo hi : ℝ) : Prop :=
  bit b*lo ≤ z ∧ v+hi*(bit b-1) ≤ z ∧ z ≤ bit b*hi ∧ z ≤ v+lo*(bit b-1)
theorem exactBinaryProduct {v z lo hi : ℝ} (b : Bool) :
    productRows b v z lo hi ↔ lo ≤ v ∧ v ≤ hi ∧ z=bit b*v := by
  cases b <;> simp [productRows,bit] <;> constructor
  all_goals first
    | rintro ⟨ha,hb,hc,hd⟩; exact ⟨by linarith,by linarith,by linarith⟩
    | rintro ⟨ha,hb,hc⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
def dualOK {p : Parameter} (d : Input p) (v : Scenario p) :=
  (∀ t e, -v.balance t (d.source e)+v.balance t (d.target e)+d.volume t*(v.origin e+v.destination e) ≤ d.transport t e) ∧
  (∀ t i, -d.holding t ≤ v.balance t i ∧ v.balance t i ≤ d.shortage t ∧
    v.balance t i+v.procurement t i ≤ d.procurement t ∧ v.procurement t i ≤ 0 ∧
    (0<p.levels → min 0 (d.procurement t-d.shortage t) ≤ v.procurement t i)) ∧
  ∀ e, v.origin e ≤ 0 ∧ v.destination e ≤ 0 ∧
    (0<p.levels → d.lowerOrigin e ≤ v.origin e ∧ d.lowerDest e ≤ v.destination e)
def inner {p : Parameter} (d : Input p) (a : Plan p) (v : Scenario p) :=
  (∑ i, ∑ t, ∑ l, endpoint (d.demand t i l) (v.demandUpper t i l)*
    (bit (v.hit i l)*v.balance t i-a.demandRate t i l)) +
  (∑ i, ∑ t, a.stock t i*((∑ l, bit (v.hit i l)*v.balance t i)-v.balance t i)) -
  (∑ i, ∑ l, endpoint (d.usability i l) (v.useUpper i l)*
    ((∑ t, a.stock t i*bit (v.hit i l)*v.balance t i)+a.usageRate i l)) +
  (∑ i, ∑ t, ∑ l, endpoint (d.supply t i l) (v.supplyUpper t i l)*
    (bit (v.hit i l)*v.procurement t i-a.supplyRate t i l)) +
  (∑ e, ∑ l, endpoint (d.available e l) (v.roadUpper e l)*
    (bit (v.hit (d.source e) l)*v.origin e+bit (v.hit (d.target e) l)*v.destination e-a.roadRate e l)) +
  (∑ e, d.nominal e*((v.origin e-(∑ l, bit (v.hit (d.source e) l)*v.origin e))+
    (v.destination e-(∑ l, bit (v.hit (d.target e) l)*v.destination e)))) -
  (∑ i, ∑ l, bit (v.hit i l)*a.occurrenceRate i l)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := supportOK
  feasible := fun d a => (∀ t i, 0 ≤ a.stock t i) ∧
    (∀ i, (∑ t, d.storing t*a.stock t i) ≤ d.space i*bit (a.opens i)) ∧
    ∀ v, dualOK d v → inner d a v ≤ a.allowance
  observe := fun _ a => a
  value := fun d a => (∑ i, d.openCost i*bit (a.opens i))+(∑ t, ∑ i, d.acquisition t*a.stock t i)+
    (∑ t, ∑ i, ∑ l, ((d.demand t i l).mean*a.demandRate t i l+(d.supply t i l).mean*a.supplyRate t i l))+
    (∑ i, ∑ l, ((d.usability i l).mean*a.usageRate i l+d.occurrence i l*a.occurrenceRate i l))+
    (∑ e, ∑ l, (d.available e l).mean*a.roadRate e l)+a.allowance
  sense := .min

end
end CompleteReliefEpigraph
