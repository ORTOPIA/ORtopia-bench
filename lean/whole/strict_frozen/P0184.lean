import Submission
import PlanGraph
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace PriceIndex
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4500
abbrev q : Parameter := ⟨1,1,2,1,1,1,1,0,0⟩
def d (price : ℝ) : Input q :=
  ⟨fun _ => false, fun _ => true,fun _ _ => 1,fun _ _ _ _ _ => 1,fun _ _ _ _ => price,
   fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ _ _ => 0,
   fun _ _ _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 2,fun _ => 1,fun _ => 2,
   fun _ => 1,fun _ => 2,fun _ _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,
   fun _ => 1,fun _ _ => 0,fun _ _ _ _ => 0,fun _ => 0,fun _ => 1⟩
def send (c : Customer q) : Plan q :=
  ⟨fun _ _ => false,fun _ _ => true,fun _ _ _ _ => false,fun _ _ _ => 0,
    fun i j _ _ _ => if i = wh (p:=q) 0 ∧ j = cust (p:=q) c then 1 else 0,
    fun _ _ _ _ => 0,fun j _ _ _ => if j=c then 0 else 1,fun _ => 0⟩
theorem accepted (p : ℝ) : (model q).accepts (d p) := by norm_num [model,d]
theorem valid (p : ℝ) : ∀ c : Customer q, (model q).feasible (d p) (send c) := by
  dsimp only [model,feasible,d,send,logistics,capital,previous,installed,incomingStock,production,q]
  norm_num [q,Loc,Plant,Warehouse,Customer,Product,Tech,Opt,Price,Year,Season,bit,allowed,wh,cust,plant,
    Fintype.sum_sum_type,Sum.forall,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.forall_fin_succ,Fin.ext_iff,Fin.val_succ]
theorem tie (p : ℝ) : ∀ c : Customer q, (model q).value (d p) (send c) = p := by
  dsimp only [model,d,send,seasonal,incomingStock,production,q]
  norm_num [q,Loc,Plant,Warehouse,Customer,Product,Tech,Opt,Price,Year,Season,bit,allowed,wh,cust,plant,
    Fintype.sum_sum_type,Sum.forall,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.forall_fin_succ,Fin.ext_iff,Fin.val_succ]
def personal (c : Customer q) := ∑ j : Customer q,
  (if j.val = 0 then (3:ℝ) else 5)*(1-(send c).unmet j 0 0 0)
theorem rewards : personal 0 = 3 ∧ personal 1 = 5 := by
  norm_num [personal,send,q,Customer,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff,Fin.val_succ]
theorem conflict (p : ℝ) : ¬ ∀ c : Customer q, Reachable (model q) (d p) (send c) (personal c) := by
  intro h
  have one (i : Customer q) : p = personal i := by
    obtain ⟨x,_,hx,v⟩ := h i
    change x=send i at hx
    subst x
    exact (tie p i).symm.trans v
  linarith [one 0,one 1,rewards.1,rewards.2]
end
end PriceIndex
#print axioms PriceIndex.accepted
#print axioms PriceIndex.valid
#print axioms PriceIndex.tie
#print axioms PriceIndex.rewards
#print axioms PriceIndex.conflict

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

namespace CustomerRates
open PriceIndex
noncomputable section
variable {p : Parameter}
set_option maxHeartbeats 7400000
set_option maxRecDepth 5000

/-- Legacy interface only has per-product prices. Let the conversion even
    choose its common price after seeing the entire new price table. -/
abbrev Selector (p : Parameter) := Profile p → Product p → Price p → Time p

def recorded (choose : Selector p) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun u => (submitted p).feasible {u.base with tariff := choose u}
  observe := fun u => (submitted p).observe {u.base with tariff := choose u}
  value := fun u => (submitted p).value {u.base with tariff := choose u}
  sense := (submitted p).sense

theorem frozenRevenue (z : ℝ) : ∀ c : Customer q, (submitted q).value (d z) (send c) = z := by
  dsimp only [submitted,d,send,q]
  norm_num [q,Loc,Plant,Warehouse,Customer,Product,Tech,Opt,Price,Year,Season,bit,allowed,wh,cust,plant,
    Fintype.sum_sum_type,Sum.forall,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.forall_fin_succ,Fin.ext_iff,Fin.val_succ]
  linarith

theorem broadcast (u : Profile q) (choose : Selector q) :
    choose u = (fun _ _ _ _ => choose u 0 0 0 0) := by
  funext i j k l
  have hi : i = 0 := by change ( _ : Fin 1) = 0; exact Subsingleton.elim _ _
  have hj : j = 0 := by change ( _ : Fin 1) = 0; exact Subsingleton.elim _ _
  have hk : k = 0 := by change ( _ : Fin 1) = 0; exact Subsingleton.elim _ _
  have hl : l = 0 := by change ( _ : Fin 1) = 0; exact Subsingleton.elim _ _
  simp [hi,hj,hk,hl]

theorem unchanged (d : Input p) (x : Plan p) (v : ℝ) :
    Reachable (recorded (fun u : Profile p => u.base.tariff)) (uniform d) x v ↔
      Reachable (submitted p) d x v := Iff.rfl

theorem noScalar (choose : Selector q) :
    ¬ Equivalent (expanded q) (recorded choose) := by
  intro h
  have reward (i : Customer q) : choose demo 0 0 0 0 = personal i := by
    obtain ⟨x,_,obs,hv⟩ := (h.2 demo distinguishes.1 _ _).mp (distinguishes.2.1 i)
    change x=send i at obs
    subst x
    change (submitted q).value {demo.base with tariff := choose demo} (send i) = _ at hv
    have hcast : choose demo = (fun _ _ _ _ => choose demo 0 0 0 0) := broadcast demo choose
    rw [hcast] at hv
    exact (frozenRevenue (choose demo 0 0 0 0) i).symm.trans hv
  linarith [reward 0,reward 1,rewards.1,rewards.2]
end
end CustomerRates
#print axioms CustomerRates.frozenRevenue
#print axioms CustomerRates.noScalar
#print axioms CustomerRates.broadcast
#print axioms CustomerRates.unchanged

open WholeReference PlanGraph Classical
open scoped BigOperators
namespace FreightGraph
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 5500
variable {p : Parameter} {d : Input p} {x : Plan p}
def clean (x : Plan p) : Prop :=
  ∀ i j m t s, allowed i j = false → x.ship i j m t s = 0

theorem arc (i j : Loc p) :
    (¬ ((∃ a b, i = plant a ∧ j = wh b) ∨
          (∃ a b, a ≠ b ∧ i = wh a ∧ j = wh b) ∨
          (∃ a b, i = wh a ∧ j = cust b))) ↔ allowed i j = false := by
  rcases i with a|⟨a|a⟩ <;> rcases j with b|⟨b|b⟩ <;> simp [plant,wh,cust,allowed]

theorem prev {n : ℕ} (u : Fin n → ℝ) (i : ℝ) (t : Fin n) :
    (if t.val = 0 then i else ∑ z : Fin n, if z.val + 1 = t.val then u z else 0) =
    previous u i t := by
  unfold previous
  split
  · rfl
  · rename_i h
    let z : Fin n := ⟨t.val-1,by omega⟩
    have e : z.val + 1 = t.val := by dsimp [z]; omega
    rw [Finset.sum_eq_single z,if_pos e]
    · intro j _ ne
      exact if_neg (fun eq => ne (Fin.ext (by omega)))
    · simp

theorem prevBit {n : ℕ} (u : Fin n → Bool) (i : Bool) (t : Fin n) :
    (if t.val = 0 then bit i else ∑ z : Fin n, if z.val + 1 = t.val ∧ u z then (1:ℝ) else 0) =
    bit (previous u i t) := by
  have h (z : Fin n) :
      (if z.val + 1 = t.val ∧ u z then (1:ℝ) else 0) =
      if z.val + 1 = t.val then bit (u z) else 0 := by
    by_cases h : z.val + 1 = t.val <;> simp [h,bit]
  simp only [h]
  rw [prev (fun j => bit (u j))]
  unfold previous
  split <;> rfl

theorem inQty (h : clean x) (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) :
    ∑ i : Loc p, x.ship i (wh j) m t s =
      (∑ i, x.ship (plant i) (wh j) m t s) +
      ∑ k, if k ≠ j then x.ship (wh k) (wh j) m t s else 0 := by
  have a (c : Customer p) : x.ship (cust c) (wh j) m t s = 0 := h _ _ _ _ _ rfl
  have b : x.ship (wh j) (wh j) m t s = 0 := h _ _ _ _ _ (by simp [allowed,wh])
  have e (k : Warehouse p) :
      (if k ≠ j then x.ship (wh k) (wh j) m t s else 0) = x.ship (wh k) (wh j) m t s := by
    by_cases q : k = j <;> simp [q,b]
  simp only [e]
  unfold wh cust at a
  simp [Loc,plant,wh,Fintype.sum_sum_type,a]

theorem outQty (h : clean x) (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) :
    ∑ i : Loc p, x.ship (wh j) i m t s =
      (∑ c, x.ship (wh j) (cust c) m t s) +
      ∑ k, if k ≠ j then x.ship (wh j) (wh k) m t s else 0 := by
  have a (c : Plant p) : x.ship (wh j) (plant c) m t s = 0 := h _ _ _ _ _ rfl
  have b : x.ship (wh j) (wh j) m t s = 0 := h _ _ _ _ _ (by simp [allowed,wh])
  have e (k : Warehouse p) :
      (if k ≠ j then x.ship (wh j) (wh k) m t s else 0) = x.ship (wh j) (wh k) m t s := by
    by_cases q : k = j <;> simp [q,b]
  simp only [e]
  unfold wh plant at a
  simp [Loc,cust,wh,Fintype.sum_sum_type,a,add_comm]

theorem inFreight (d : Input p) (x : Plan p) (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) :
    incomingStock d x j m t s =
      (∑ i, x.ship (plant i) (wh j) m t s / d.frequency (plant i) j) +
      ∑ k, if k ≠ j then x.ship (wh k) (wh j) m t s / d.frequency (wh k) j else 0 := by
  simp [incomingStock,Loc,wh,plant,allowed,Fintype.sum_sum_type]



theorem expenditure (d : Input p) (x : Plan p) (t : Year p) :
    capital d x t =
      (∑ i, d.openingCost (plant i) t * (bit (x.plantOpen i t) -
        (if t.val = 0 then bit (d.initialPlant i) else
          ∑ z, if z.val + 1 = t.val ∧ x.plantOpen i z then 1 else 0))) +
      (∑ i, d.openingCost (wh i) t * (bit (x.warehouseOpen i t) -
        (if t.val = 0 then bit (d.initialWarehouse i) else
          ∑ z, if z.val + 1 = t.val ∧ x.warehouseOpen i z then 1 else 0))) +
      ∑ i, ∑ o, ∑ e, d.installCost i e o t * bit (x.install i e o t) := by
  simp only [capital,prevBit,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem dispatch (h : clean x) (d : Input p) (j : Warehouse p) (t : Year p) (s : Season p) :
    (∑ i : Loc p, ∑ m, d.outputFactor m*x.ship (wh j) i m t s) =
      ∑ m, d.outputFactor m*((∑ c, x.ship (wh j) (cust c) m t s) +
        ∑ k, if k ≠ j then x.ship (wh j) (wh k) m t s else 0) := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,outQty h]

theorem constraints (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ feasible d x := by
  constructor
  · intro h
    rcases h with ⟨_one,limit,total,ship,_prod,stock,inv,op,ow,arcP,arcW,arcC,store,out,opt,pos,use,site,budget,nn,terminal⟩
    have cleanX : clean x := fun i j m t s e => (ship i j m t s).2 ((arc i j).mpr e)
    refine ⟨fun i t => ?_,fun i t => ?_,fun i o t => ⟨pos i o t,opt i o t⟩,site,?_,nn,?_,terminal⟩
    · rw [← prevBit]
      exact op i t
    · rw [← prevBit]
      exact ow i t
    · intro t s
      refine ⟨fun i j m => ⟨(ship i j m t s).1,cleanX i j m t s⟩,?_,?_,fun i j => arcC i j t s,?_,?_,fun i o => use i o t s⟩
      · intro j m
        refine ⟨stock j m t s,?_⟩
        simp only [← prev,inQty cleanX,outQty cleanX,← add_assoc]
        exact inv j m t s
      · intro i j a
        rcases i with k|⟨k|k⟩
        · exact arcP k j t s
        · exact arcW k j t s (of_decide_eq_true a)
        · contradiction
      · intro c m
        have b := limit c m (x.price m t s) t s
        have g := total c m t s
        simp [mul_ite] at b g
        exact ⟨b.1,b.2,g⟩
      · intro j
        rw [dispatch cleanX]
        simp only [inFreight,← add_assoc]
        exact ⟨store j t s,out j t s⟩
    · intro t
      rw [expenditure,← prev]
      exact budget t
  · rintro ⟨op,ow,opt,site,log,nn,budget,terminal⟩
    have cleanX : clean x := fun i j m t s => ((log t s).1 i j m).2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i o t => (opt i o t).2,
      fun i o t => (opt i o t).1,fun i o t s => (log t s).2.2.2.2.2.2 i o,site,?_,nn,terminal⟩
    · intros; simp
    · intro c m l t s
      by_cases e : x.price m t s = l
      · subst l
        have b := (log t s).2.2.2.2.1 c m
        simpa using And.intro b.1 b.2.1
      · simp [e]
    · intro c m t s
      simp [mul_ite]
      exact ((log t s).2.2.2.2.1 c m).2.2
    · intro i j m t s
      exact ⟨((log t s).1 i j m).1,fun e => cleanX i j m t s ((arc i j).mp e)⟩
    · intro i m t s
      have b (v : Finset (Warehouse p)) : 0 ≤ ∑ j in v, x.ship (plant i) (wh j) m t s := by
        induction v using Finset.induction with
        | empty => simp
        | @insert j v hj ih =>
          rw [Finset.sum_insert hj]
          exact add_nonneg (((log t s).1 (plant i) (wh j) m).1) ih
      exact b Finset.univ
    · intro j m t s
      exact ((log t s).2.1 j m).1
    · intro j m t s
      have h := ((log t s).2.1 j m).2
      simp only [← prev,inQty cleanX,outQty cleanX,← add_assoc] at h
      exact h
    · intro i t
      have h := op i t
      rw [← prevBit] at h
      exact h
    · intro i t
      have h := ow i t
      rw [← prevBit] at h
      exact h
    · intro i j t s
      exact (log t s).2.2.1 (plant i) j rfl
    · intro i j t s ne
      exact (log t s).2.2.1 (wh i) j (decide_eq_true ne)
    · intro i j t s
      exact (log t s).2.2.2.1 i j
    · intro j t s
      have b := ((log t s).2.2.2.2.2.1 j).1
      simp only [inFreight,← add_assoc] at b
      exact b
    · intro j t s
      have b := ((log t s).2.2.2.2.2.1 j).2
      rw [dispatch cleanX] at b
      exact b
    · intro t
      have b := budget t
      rw [expenditure,← prev] at b
      exact b


open CustomerRates

def billed (d : Input p) (x : Plan p) (t : Year p) (s : Season p) (i j : Loc p) : ℝ :=
    ∑ m, d.transportCost i j m*x.ship i j m t s

theorem freight (h : clean x) (d : Input p) (t : Year p) (s : Season p) :
    (∑ i : Loc p, ∑ j : Loc p, billed d x t s i j) =
      (∑ i, ∑ j, billed d x t s (plant i) (wh j)) +
      ((∑ i, ∑ j, if i ≠ j then billed d x t s (wh i) (wh j) else 0) +
       ∑ i, ∑ c, billed d x t s (wh i) (cust c)) := by
  have n (i j : Loc p) (e : allowed i j = false) : billed d x t s i j = 0 := by
    unfold billed
    exact Finset.sum_eq_zero (fun m _ => by rw [h _ _ _ _ _ e,mul_zero])
  have n1 (i j : Plant p) := n (plant i) (plant j) rfl
  have n2 (i : Plant p) (c : Customer p) := n (plant i) (cust c) rfl
  have n3 (j : Warehouse p) (i : Plant p) := n (wh j) (plant i) rfl
  have n4 (c : Customer p) (j : Loc p) := n (cust c) j (by cases j <;> rfl)
  have diag (j k : Warehouse p) :
      (if j ≠ k then billed d x t s (wh j) (wh k) else 0) = billed d x t s (wh j) (wh k) := by
    by_cases eq : j = k
    · subst k
      simp [n (wh j) (wh j) (by simp [allowed,wh])]
    · simp [eq]
  simp only [diag]
  unfold plant at n1
  unfold wh plant at n3
  unfold cust plant at n2
  unfold cust at n4
  simp [Loc,cust,wh,plant,Fintype.sum_sum_type,n1,n2,n3,n4,Finset.sum_add_distrib,add_assoc]

theorem revenueTier (u : Profile p) (x : Plan p) (t : Year p) (s : Season p) (c : Customer p) (m : Product p) :
    (∑ l, (u.rate c m l t s * u.base.demand c m l t s * (if x.price m t s = l then 1 else 0) -
      (u.rate c m l t s + u.base.shortageCost c m) * (if x.price m t s = l then x.unmet c m t s else 0))) =
      u.rate c m (x.price m t s) t s * (u.base.demand c m (x.price m t s) t s - x.unmet c m t s) -
        u.base.shortageCost c m * x.unmet c m t s := by
  rw [Finset.sum_eq_single (x.price m t s)]
  · simp [mul_sub,add_mul,sub_sub]
  · intro l _ ne
    simp [Ne.symm ne]
  · simp

theorem holding (d : Input p) (x : Plan p) (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) :
    incomingStock d x j m t s / 2 =
      (∑ i, x.ship (plant i) (wh j) m t s / (2*d.frequency (plant i) j)) +
      ∑ k, if k ≠ j then x.ship (wh k) (wh j) m t s / (2*d.frequency (wh k) j) else 0 := by
  rw [inFreight,add_div,Finset.sum_div,Finset.sum_div]
  have u (P : Prop) [Decidable P] (v : ℝ) :
      (if P then v else 0) / 2 = if P then v / 2 else 0 := by
    by_cases e : P <;> simp [e]
  simp only [u,div_div,mul_comm]


def gross (u : Profile p) (x : Plan p) (t : Year p) (s : Season p) : ℝ :=
  let d := u.base
  (∑ c, ∑ m, ∑ l, (u.rate c m l t s * d.demand c m l t s * (if x.price m t s = l then 1 else 0) -
    (u.rate c m l t s + d.shortageCost c m) * (if x.price m t s = l then x.unmet c m t s else 0))) -
  (∑ i, ∑ m, (∑ o, d.manufacturingCost i o m) * production x i m t s) -
  (∑ j, ∑ m, d.holdingCost j m * ((x.stock j m t s +
    (∑ i, x.ship (plant i) (wh j) m t s / (2*d.frequency (plant i) j))) +
    ∑ k, if k ≠ j then x.ship (wh k) (wh j) m t s / (2*d.frequency (wh k) j) else 0)) -
  (∑ i, ∑ j, billed d x t s (plant i) (wh j)) -
  (∑ i, ∑ j, if i ≠ j then billed d x t s (wh i) (wh j) else 0) -
   ∑ i, ∑ c, billed d x t s (wh i) (cust c)

def fixed (d : Input p) (x : Plan p) (t : Year p) : ℝ :=
  (∑ i, ∑ o, ∑ e, d.optionCost i e o t *
      ∑ z, if z.val ≤ t.val ∧ x.install i e o z then 1 else 0) +
  (∑ i, d.operatingCost (plant i) t * bit (x.plantOpen i t)) +
   ∑ j, d.operatingCost (wh j) t * bit (x.warehouseOpen j t)

/-- All decisions, feasibility and pricing-tier algebra are taken from the
    frozen AST. Only the tariff parameter now receives the customer index. -/
def indexed (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun u => (submitted p).feasible u.base
  observe := fun u => (submitted p).observe u.base
  value := fun u x =>
    (∑ t, ∑ s, gross u x t s) - (∑ t, fixed u.base x t) +
    u.base.interest (Fin.last (p.extraYears+1)) * x.money (Fin.last (p.extraYears+1))
  sense := (submitted p).sense

/-- On common tariffs the normalized model is definitionally the frozen model
    even at infeasible assignments, before using any algebraic identities. -/
theorem original (d : Input p) (x : Plan p) :
    (indexed p).value (uniform d) x = (submitted p).value d x ∧
    ((indexed p).feasible (uniform d) x ↔ (submitted p).feasible d x) ∧
    (indexed p).observe (uniform d) x = (submitted p).observe d x := ⟨rfl,Iff.rfl,rfl⟩

theorem seasonalValue (h : clean x) (u : Profile p) (t : Year p) (s : Season p) :
    gross u x t s = sales u x t s := by
  have cost (i : Plant p) (m : Product p) :
      (∑ o, u.base.manufacturingCost i o m)*production x i m t s =
      production x i m t s * ∑ o, u.base.manufacturingCost i o m := mul_comm _ _
  have f := freight h u.base t s
  unfold billed at f
  simp only [gross,sales,revenueTier,cost,holding,add_assoc,← sub_add_eq_sub_sub,billed,f]

theorem fixedValue (d : Input p) (x : Plan p) (t : Year p) :
    fixed d x t =
      (∑ i, ∑ e, ∑ o, ∑ z, if z ≤ t then bit (x.install i e o z)*d.optionCost i e o t else 0) +
      (∑ i, bit (x.plantOpen i t)*d.operatingCost (plant i) t) +
       ∑ j, bit (x.warehouseOpen j t)*d.operatingCost (wh j) t := by
  have term (i : Plant p) (o : Tech p) (e : Opt p) :
      d.optionCost i e o t * (∑ z, if z.val ≤ t.val ∧ x.install i e o z then 1 else 0) =
      ∑ z, if z ≤ t then bit (x.install i e o z)*d.optionCost i e o t else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases a : z.val ≤ t.val <;> cases b : x.install i e o z <;> simp [a,b,Fin.le_def,bit]
  simp only [fixed,term,mul_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem score (u : Profile p) (x : Plan p) (h : feasible u.base x) :
    (indexed p).value u x = (expanded p).value u x := by
  have c : clean x := fun i j m t s => ((h.2.2.2.2.1 t s).1 i j m).2
  simp only [indexed,expanded,seasonalValue c,fixedValue]

theorem restored (p : Parameter) : Equivalent (expanded p) (indexed p) := by
  refine ⟨rfl,?_⟩
  intro u _ y v
  constructor
  · rintro ⟨x,h,o,e⟩
    exact ⟨x,(constraints _ _).mpr h,o,(score u x h).trans e⟩
  · rintro ⟨x,h,o,e⟩
    have a := (constraints u.base x).mp h
    exact ⟨x,a,o,(score u x a).symm.trans e⟩

/-- For the legacy input contract the actual frozen AST already has the
    full reference graph. No witness-specific reduction is involved. -/
theorem legacy (p : Parameter) : Equivalent (model p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d h x v
  exact (restored p).2 (uniform d) h x v
end
end FreightGraph
#print axioms FreightGraph.constraints
#print axioms FreightGraph.original
#print axioms FreightGraph.score
#print axioms FreightGraph.restored
#print axioms FreightGraph.legacy
