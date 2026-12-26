import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  plants : Nat
  warehouses : Nat
  customers : Nat
  products : Nat
  technologies : Nat
  options : Nat
  prices : Nat
  extraYears : Nat
  extraSeasons : Nat

abbrev Plant (p : Parameter) := Fin p.plants
abbrev Warehouse (p : Parameter) := Fin p.warehouses
abbrev Customer (p : Parameter) := Fin p.customers
abbrev Product (p : Parameter) := Fin p.products
abbrev Tech (p : Parameter) := Fin p.technologies
abbrev Opt (p : Parameter) := Fin p.options
abbrev Price (p : Parameter) := Fin p.prices
abbrev Year (p : Parameter) := Fin (p.extraYears+1)
abbrev Season (p : Parameter) := Fin (p.extraSeasons+1)
abbrev Time (p : Parameter) := Year p → Season p → ℝ
abbrev Loc (p : Parameter) := Sum (Plant p) (Sum (Warehouse p) (Customer p))
abbrev plant {p : Parameter} (i : Plant p) : Loc p := .inl i
abbrev wh {p : Parameter} (i : Warehouse p) : Loc p := .inr (.inl i)
abbrev cust {p : Parameter} (i : Customer p) : Loc p := .inr (.inr i)
def allowed {p : Parameter} : Loc p → Loc p → Bool
  | .inl _, .inr (.inl _) => true
  | .inr (.inl a), .inr (.inl b) => decide (a ≠ b)
  | .inr (.inl _), .inr (.inr _) => true
  | _, _ => false

structure Input (p : Parameter) where
  initialPlant : Plant p → Bool
  initialWarehouse : Warehouse p → Bool
  initialStock : Warehouse p → Product p → ℝ
  demand : Customer p → Product p → Price p → Time p
  tariff : Customer p → Product p → Price p → Time p
  manufacturingCost : Plant p → Tech p → Product p → Time p
  holdingCost : Warehouse p → Product p → Time p
  frequency : Loc p → Warehouse p → Product p → Time p
  shortageCost : Customer p → Product p → ℝ
  transportCost : Loc p → Loc p → Product p → Time p
  optionCost : Plant p → Opt p → Tech p → Year p → ℝ
  operatingCost : Loc p → Year p → ℝ
  freightFactor : Product p → ℝ
  freightLimit : Loc p → Time p
  storageFactor : Product p → ℝ
  space : Warehouse p → Time p
  outputFactor : Warehouse p → Product p → ℝ
  outputLimit : Warehouse p → Time p
  optionCapacity : Plant p → Tech p → Opt p → Year p → ℝ
  productionFactor : Plant p → Tech p → Product p → ℝ
  usageLimit : Plant p → Tech p → Time p
  capacityFactor : Plant p → Tech p → ℝ
  siteCapacity : Plant p → Year p → ℝ
  openingCost : Loc p → Year p → ℝ
  installCost : Plant p → Opt p → Tech p → Year p → ℝ
  budget : Year p → ℝ
  interest : Fin (p.extraYears+2) → ℝ

structure Plan (p : Parameter) where
  plantOpen : Plant p → Year p → Bool
  warehouseOpen : Warehouse p → Year p → Bool
  install : Plant p → Opt p → Tech p → Year p → Bool
  price : Product p → Year p → Season p → Price p
  ship : Loc p → Loc p → Product p → Time p
  stock : Warehouse p → Product p → Time p
  unmet : Customer p → Product p → Time p
  money : Fin (p.extraYears+2) → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def previous {n : Nat} {α : Type} (series : Fin n → α) (init : α) (t : Fin n) : α :=
  if t.val = 0 then init else series ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

def production {p : Parameter} (x : Plan p) (i : Plant p) (m : Product p) (t : Year p) (s : Season p) :=
  ∑ j, x.ship (plant i) (wh j) m t s
def installed {p : Parameter} (d : Input p) (x : Plan p) (i : Plant p) (o : Tech p) (t : Year p) : ℝ :=
  ∑ u, if u ≤ t then ∑ e, d.optionCapacity i o e u * bit (x.install i e o u) else 0
def incomingStock {p : Parameter} (d : Input p) (x : Plan p) (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) : ℝ :=
  ∑ i : Loc p, if allowed i (wh j) then x.ship i (wh j) m t s / d.frequency i j m t s else 0
def capital {p : Parameter} (d : Input p) (x : Plan p) (t : Year p) : ℝ :=
  (∑ i, (bit (x.plantOpen i t)-bit (previous (x.plantOpen i) (d.initialPlant i) t))*d.openingCost (plant i) t) +
  (∑ j, (bit (x.warehouseOpen j t)-bit (previous (x.warehouseOpen j) (d.initialWarehouse j) t))*d.openingCost (wh j) t) +
  ∑ i, ∑ e, ∑ o, bit (x.install i e o t)*d.installCost i e o t

def logistics {p : Parameter} (d : Input p) (x : Plan p) (t : Year p) (s : Season p) : Prop :=
  (∀ i j m, 0 ≤ x.ship i j m t s ∧ (allowed i j = false → x.ship i j m t s = 0)) ∧
  (∀ j m, let priorYear := previous (fun u => x.stock j m u (Fin.last p.extraSeasons)) (d.initialStock j m) t
          0 ≤ x.stock j m t s ∧ previous (x.stock j m t) priorYear s +
            (∑ i : Loc p, x.ship i (wh j) m t s) = x.stock j m t s + ∑ i : Loc p, x.ship (wh j) i m t s) ∧
  (∀ i j, allowed i (wh j) = true → (∑ m, d.freightFactor m*x.ship i (wh j) m t s) ≤
    d.freightLimit i t s*bit (x.warehouseOpen j t)) ∧
  (∀ j c, (∑ m, d.freightFactor m*x.ship (wh j) (cust c) m t s) ≤ d.freightLimit (wh j) t s) ∧
  (∀ c m, let required := d.demand c m (x.price m t s) t s
          0 ≤ x.unmet c m t s ∧ x.unmet c m t s ≤ required ∧
            (∑ j, x.ship (wh j) (cust c) m t s) + x.unmet c m t s = required) ∧
  (∀ j, (∑ m, d.storageFactor m*(x.stock j m t s + incomingStock d x j m t s)) ≤ d.space j t s*bit (x.warehouseOpen j t) ∧
    (∑ n : Loc p, ∑ m, d.outputFactor j m*x.ship (wh j) n m t s) ≤ d.outputLimit j t s*bit (x.warehouseOpen j t)) ∧
  (∀ i o, (∑ m, d.productionFactor i o m*production x i m t s) ≤ d.usageLimit i o t s*installed d x i o t)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i t, bit (previous (x.plantOpen i) (d.initialPlant i) t) ≤ bit (x.plantOpen i t)) ∧
  (∀ j t, bit (previous (x.warehouseOpen j) (d.initialWarehouse j) t) ≤ bit (x.warehouseOpen j t)) ∧
  (∀ i o t, 0 ≤ installed d x i o t ∧ (∑ e, bit (x.install i e o t)) ≤ bit (x.plantOpen i t)) ∧
  (∀ i t, (∑ o, d.capacityFactor i o*installed d x i o t) ≤ d.siteCapacity i t*bit (x.plantOpen i t)) ∧
  (∀ t s, logistics d x t s) ∧ (∀ k, 0 ≤ x.money k) ∧
  (∀ t : Year p, 0 ≤ capital d x t ∧ capital d x t + x.money t.castSucc = d.budget t +
    previous (fun u : Year p => d.interest u.castSucc * x.money u.castSucc) 0 t) ∧
  x.money (Fin.last (p.extraYears+1)) = d.interest (Fin.last p.extraYears).castSucc * x.money (Fin.last p.extraYears).castSucc

def seasonal {p : Parameter} (d : Input p) (x : Plan p) (t : Year p) (s : Season p) : ℝ :=
  (∑ c, ∑ m, (d.tariff c m (x.price m t s) t s * (d.demand c m (x.price m t s) t s - x.unmet c m t s) -
    d.shortageCost c m * x.unmet c m t s)) -
  (∑ i, ∑ m, production x i m t s * ∑ o, d.manufacturingCost i o m t s) -
  (∑ j, ∑ m, d.holdingCost j m t s * (x.stock j m t s + incomingStock d x j m t s/2)) -
  ∑ i : Loc p, ∑ j : Loc p, ∑ m, d.transportCost i j m t s*x.ship i j m t s

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ j m, 0 ≤ d.initialStock j m) ∧
    (∀ i j, WholeReference.allowed i (WholeReference.wh j) = true → ∀ m t s, 0 < d.frequency i j m t s)
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ t, ∑ s, seasonal d x t s) -
    (∑ t, ((∑ i, ∑ e, ∑ o, ∑ u, if u ≤ t then bit (x.install i e o u)*d.optionCost i e o t else 0) +
      (∑ i, bit (x.plantOpen i t)*d.operatingCost (plant i) t) + ∑ j, bit (x.warehouseOpen j t)*d.operatingCost (wh j) t)) +
    d.interest (Fin.last (p.extraYears+1)) * x.money (Fin.last (p.extraYears+1))
  sense := .max

end
end WholeReference
