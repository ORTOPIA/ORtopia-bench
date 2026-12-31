/- A customer tariff changes the revenue term only. The shared product price
   tier, demand, shipment and all cash/capacity restrictions are untouched. -/
namespace CustomerRates
open PriceIndex
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 4500
variable {p : Parameter}
structure Profile (p : Parameter) where
  base : Input p
  rate : Customer p → Product p → Price p → Time p

def uniform (u : Input p) : Profile p := ⟨u, fun _ => u.tariff⟩
def sales (u : Profile p) (x : Plan p) (t : Year p) (s : Season p) : ℝ :=
  let d := u.base
  (∑ c, ∑ m, (u.rate c m (x.price m t s) t s * (d.demand c m (x.price m t s) t s - x.unmet c m t s) -
    d.shortageCost c m * x.unmet c m t s)) -
  (∑ i, ∑ m, production x i m t s * ∑ o, d.manufacturingCost i o m) -
  (∑ j, ∑ m, d.holdingCost j m * (x.stock j m t s + incomingStock d x j m t s/2)) -
  ∑ i : Loc p, ∑ j : Loc p, ∑ m, d.transportCost i j m*x.ship i j m t s

def expanded (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun u => (model p).accepts u.base
  feasible := fun u x => feasible u.base x
  observe := fun _ x => x
  value := fun u x =>
    let d := u.base
    (∑ t, ∑ s, sales u x t s) -
    (∑ t, ((∑ i, ∑ e, ∑ o, ∑ z, if z ≤ t then bit (x.install i e o z)*d.optionCost i e o t else 0) +
      (∑ i, bit (x.plantOpen i t)*d.operatingCost (plant i) t) + ∑ j, bit (x.warehouseOpen j t)*d.operatingCost (wh j) t)) +
    d.interest (Fin.last (p.extraYears+1)) * x.money (Fin.last (p.extraYears+1))
  sense := .max

theorem restriction (u : Input p) : (expanded p).sense = (model p).sense ∧
    ((expanded p).accepts (uniform u) ↔ (model p).accepts u) ∧
    ∀ x v, Reachable (expanded p) (uniform u) x v ↔ Reachable (model p) u x v :=
  ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl⟩

def demo : Profile q := ⟨d 0, fun c _ _ _ _ => if c.val = 0 then 3 else 5⟩
theorem revenue : ∀ c : Customer q, (expanded q).value demo (send c) = personal c := by
  dsimp only [expanded,demo,d,send,sales,incomingStock,production,q,personal]
  norm_num [q,Loc,Plant,Warehouse,Customer,Product,Tech,Opt,Price,Year,Season,bit,allowed,wh,cust,plant,
    Fintype.sum_sum_type,Sum.forall,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.forall_fin_succ,Fin.ext_iff,Fin.val_succ]

theorem distinguishes : (expanded q).accepts demo ∧
    (∀ c, Reachable (expanded q) demo (send c) (personal c)) ∧
    personal 0 = 3 ∧ personal 1 = 5 ∧
    ∀ z, ¬ ∀ c, Reachable (model q) (d z) (send c) (personal c) :=
  ⟨accepted 0,fun c => ⟨send c,valid 0 c,rfl,revenue c⟩,rewards.1,rewards.2,conflict⟩
end
end CustomerRates
#print axioms CustomerRates.restriction
#print axioms CustomerRates.revenue
#print axioms CustomerRates.distinguishes
