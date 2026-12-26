import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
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
set_option maxHeartbeats 7600000
namespace Invest
variable {p : GParam} (d : GInput p) (x : GPlan p)
theorem arc (i j : Loc p) :
    ((∃ a b,i=plant a ∧ j=wh b) ∨ (∃ a b,i=wh a ∧ j=wh b ∧ a≠b) ∨
    (∃ a b,i=wh a ∧ j=cust b)) ↔ allowed i j=true := by
  rcases i with a|(a|a) <;> rcases j with b|(b|b) <;> simp [allowed,plant,wh,cust]
theorem inner (i : Loc p) (j : Warehouse p) :
    ((∃ a,i=plant a) ∨ (∃ a,i=wh a ∧ a≠j)) ↔ allowed i (wh j)=true := by
  rcases i with a|(a|a) <;> simp [allowed,plant,wh]
theorem pv {n : Nat} (f : Fin n → ℝ) (t : Fin n) :
    (∑ u,if u.val+1=t.val then f u else 0) = previous f 0 t := by
  by_cases h : t.val=0
  · simp [previous,h]
  let a : Fin n := ⟨t.val-1,by omega⟩
  rw [Finset.sum_eq_single a]
  · simp only [previous,if_neg h,if_pos (show a.val+1=t.val by dsimp [a];omega)]
  · exact fun b _ e => if_neg (fun e1 => e (Fin.ext (by dsimp [a];omega)))
  · simp
theorem prior {n : Nat} (f : Fin n → Bool) (init : Bool) (t : Fin n) :
    bit (previous f init t) = if t.val=0 then bit init else previous (fun u => bit (f u)) 0 t := by
  by_cases h : t.val=0 <;> simp [previous,h]
def prevStock (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) :=
  previous (x.stock j m t) (previous (fun u => x.stock j m u (Fin.last p.extraSeasons)) (d.initialStock j m) t) s
theorem stock (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) :
    prevStock d x j m t s = if s.val>0 then previous (x.stock j m t) 0 s else
      if t.val=0 then d.initialStock j m else previous (fun u => x.stock j m u (Fin.last p.extraSeasons)) 0 t := by
  by_cases a : s.val=0
  · by_cases b : t.val=0 <;> simp [prevStock,previous,a,b]
  · simp [prevStock,previous,a,Nat.pos_of_ne_zero a]
theorem install (i : Plant p) (o : Tech p) (t : Year p) :
    installed d x i o t = ∑ e,∑ u,if u ≤ t then d.optionCapacity i o e u * bit (x.install i e o u) else 0 := by
  simp only [installed,Finset.mul_sum,mul_ite,mul_zero]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  by_cases e : u≤t <;> simp [e]
def good (t : Year p) (s : Season p) :=
  ∀ i j m,0 ≤ x.ship i j m t s ∧ (allowed i j = false → x.ship i j m t s=0)
theorem base (i j : Loc p) (m : Product p) (t : Year p) (s : Season p) :
    (if allowed i j=true then x.ship i j m t s ≥ 0 else x.ship i j m t s = 0) ↔
    (0 ≤ x.ship i j m t s ∧ (allowed i j=false → x.ship i j m t s = 0)) := by
  cases h : allowed i j
  · simp;exact fun e => le_of_eq e.symm
  · simp
theorem incoming (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) (g : good x t s) :
    (∑ i,x.ship i (wh j) m t s) =
    (∑ i,x.ship (plant i) (wh j) m t s) + ∑ i,if i≠j then x.ship (wh i) (wh j) m t s else 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have n : ∀ c, x.ship (cust c) (wh j) m t s = 0 := fun c => (g _ _ _).2 rfl
  have nn : x.ship (wh j) (wh j) m t s=0 := (g _ _ _).2 (by simp [allowed,wh])
  simp only [cust] at n
  simp only [n,Finset.sum_const_zero,add_zero]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl;intro i _
  by_cases e : i=j
  · subst i;exact (if_neg (not_not.mpr rfl)).trans nn.symm |>.symm
  · exact (if_pos e).symm
theorem outgoing (j : Warehouse p) (m : Product p) (t : Year p) (s : Season p) (g : good x t s) :
    (∑ i,x.ship (wh j) i m t s) =
    (∑ i,x.ship (wh j) (cust i) m t s) + ∑ i,if i≠j then x.ship (wh j) (wh i) m t s else 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have n : ∀ c,x.ship (wh j) (plant c) m t s=0 := fun c => (g _ _ _).2 rfl
  have nn : x.ship (wh j) (wh j) m t s=0 := (g _ _ _).2 (by simp [allowed,wh])
  simp only [plant] at n
  simp only [n,Finset.sum_const_zero,zero_add]
  rw [add_comm]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl;intro i _
  by_cases e : i=j
  · subst i;rw [if_neg (not_not.mpr rfl)];exact nn
  · exact (if_pos e).symm
theorem balance (t : Year p) (s : Season p) (g : good x t s) (j : Warehouse p) (m : Product p) :
  (prevStock d x j m t s + (∑ i,x.ship i (wh j) m t s) =
    x.stock j m t s + ∑ i,x.ship (wh j) i m t s) ↔
  ((if s.val>0 then previous (x.stock j m t) 0 s else
    if t.val=0 then d.initialStock j m else previous (fun u => x.stock j m u (Fin.last p.extraSeasons)) 0 t) +
   (∑ i,x.ship (plant i) (wh j) m t s) + (∑ i,if i≠j then x.ship (wh i) (wh j) m t s else 0) =
    x.stock j m t s + ((∑ i,x.ship (wh j) (cust i) m t s) + ∑ i,if i≠j then x.ship (wh j) (wh i) m t s else 0)) := by
  rw [stock,incoming _ _ _ _ _ g,outgoing _ _ _ _ _ g,add_assoc]
theorem output (t : Year p) (s : Season p) (g : good x t s) (j : Warehouse p) :
    (∑ i,∑ m,d.outputFactor j m*x.ship (wh j) i m t s) =
    ∑ m,d.outputFactor j m *((∑ i,x.ship (wh j) (cust i) m t s) + ∑ i,if i≠j then x.ship (wh j) (wh i) m t s else 0) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro m _
  rw [← Finset.mul_sum,outgoing _ _ _ _ _ g]
theorem rows : feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [submitted]
  simp only [arc,base,inner,pv]
  have bu (t : Year p) : capital d x t =
     (∑ i,d.openingCost (plant i) t*(bit (x.plantOpen i t)-
       (if t.val=0 then bit (d.initialPlant i) else previous (fun u => bit (x.plantOpen i u)) 0 t))) +
     (∑ j,d.openingCost (wh j) t*(bit (x.warehouseOpen j t)-
       (if t.val=0 then bit (d.initialWarehouse j) else previous (fun u => bit (x.warehouseOpen j u)) 0 t))) +
     ∑ i,∑ e,∑ o,d.installCost i e o t*bit (x.install i e o t) := by
    simp only [capital,prior,mul_comm]
  simp only [feasible,logistics,prior,install,bu]
  constructor
  · rintro ⟨a,b,m,q,g,r,u,v⟩
    refine ⟨fun i j m t s => (g t s).1 i j m,a,b,?_,?_,?_,fun i j t s => (g t s).2.2.1 i j,
      fun j c t s => (g t s).2.2.2.1 j c,fun j t s => ((g t s).2.2.2.2.2.1 j).1,?_,
      fun i o t => (m i o t).2,fun i o t s => ⟨(m i o t).1,(g t s).2.2.2.2.2.2 i o⟩,
      q,fun t => ⟨(u t).1,r _,(u t).2⟩,r _,v⟩
    · intro c m t s
      have e := (g t s).2.2.2.2.1 c m
      exact ⟨e.1,e.2.1⟩
    · exact fun c m t s => ((g t s).2.2.2.2.1 c m).2.2
    · intro j m t s
      have e := (g t s).2.1 j m
      exact ⟨e.1,(balance d x t s (g t s).1 j m).mp e.2⟩
    · intro j t s
      have e := ((g t s).2.2.2.2.2.1 j).2
      rw [output d x t s (g t s).1 j] at e
      exact e
  · rintro ⟨a,b,c,u,v,z,e,f,l,n,i,o,m,g,r,t⟩
    refine ⟨b,c,fun j q k => ⟨(o j q k 0).1,i j q k⟩,m,?_,?_,fun k => ⟨(g k).1,(g k).2.2⟩,t⟩
    · intro k s
      have goodX : good x k s := fun j h r => a j h r k s
      refine ⟨goodX,?_,fun j h => e j h k s,fun j h => f j h k s,?_,?_,fun j q => (o j q k s).2⟩
      · exact fun j h => ⟨(z j h k s).1,(balance d x k s goodX j h).mpr (z j h k s).2⟩
      · exact fun j h => ⟨(u j h k s).1,(u j h k s).2,v j h k s⟩
      · intro j;rw [output d x k s goodX j]
        exact ⟨l j k s,n j k s⟩
    · intro k
      exact Fin.lastCases (motive:=fun z => 0 ≤ x.money z) r (fun y => (g y).2.1) k
variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
theorem flip (f : A → B → C → D → ℝ) :
    (∑ a,∑ b,∑ c,∑ d,f a b c d) = ∑ c,∑ d,∑ a,∑ b,f a b c d := by
  have h := (Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i : A × B => fun j : C × D => f i.1 i.2 j.1 j.2))
  simpa only [Fintype.sum_prod_type] using h
theorem flip5 (f : A → B → C → D → E → ℝ) :
    (∑ a,∑ b,∑ c,∑ d,∑ e,f a b c d e) = ∑ d,∑ e,∑ a,∑ b,∑ c,f a b c d e := by
  simpa only [Fintype.sum_prod_type] using (flip (fun i : A × B => f i.1 i.2))
theorem cost (h : feasible d x) : (submitted p).value d x = (gold p).value d x := by
  have allowedCost (i j : Loc p) (m : Product p) (t : Year p) (s : Season p) :
      (if allowed i j=true then d.transportCost i j m t s*x.ship i j m t s else 0) =
       d.transportCost i j m t s*x.ship i j m t s := by
    cases e : allowed i j
    · simp [((h.2.2.2.2.1 t s).1 i j m).2 e]
    · simp
  dsimp only [submitted,gold,WholeReference.model,seasonal]
  simp only [arc,inner,allowedCost,Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·) _ rfl
  apply congrArg₂ (· - ·)
  · rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub]
    apply congrArg₂ (· - ·)
    · apply congrArg₂ (· - ·)
      · apply congrArg₂ (· - ·)
        · simp only [← Finset.sum_sub_distrib]
          exact flip (fun c m t s => d.tariff c m (x.price m t s) t s * (d.demand c m (x.price m t s) t s - x.unmet c m t s) - d.shortageCost c m * x.unmet c m t s)
        · exact flip (fun i m t s => production x i m t s * ∑ o,d.manufacturingCost i o m t s)
      · exact flip (fun j m t s => d.holdingCost j m t s*(x.stock j m t s + incomingStock d x j m t s/2))
    · exact flip5 (fun i j m t s => d.transportCost i j m t s*x.ship i j m t s)
  · simp only [bit,Finset.mul_sum,mul_ite,ite_mul,mul_zero,zero_mul,mul_comm]
    all_goals rfl
end Invest
theorem fullClaim : ∀ p,PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p;apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(Invest.rows d x).mp h,rfl,Invest.cost d x h⟩
  · exact fun d _ x h => ⟨x,(Invest.rows d x).mpr h,rfl,(Invest.cost d x ((Invest.rows d x).mpr h)).symm⟩
end
#print axioms Invest.rows
#print axioms fullClaim

theorem R20Graph : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R20Graph
#check R20Graph
#check Invest.rows
#check fullClaim
