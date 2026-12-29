import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open WholeReference
open scoped BigOperators
noncomputable section

theorem pick {n : Nat} (f : Fin (n+1) → Nat) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), (if j.val = i.val then 1 else 0) * f j) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [show j.val ≠ i.val from fun he => h (Fin.ext he)]
  · simp
theorem tru {α : Sort _} : (∀ _ : α, True) ↔ True := ⟨fun _ => trivial,fun _ _ => trivial⟩
theorem cap (b : Bool) : (if b then (1:Nat) else 0) ≤ 1 := by cases b <;> simp
theorem castIf (b : Prop) [Decidable b] (a z : Nat) :
    (↑(if b then a else z) : ℝ) = if b then (↑a : ℝ) else ↑z := by split <;> rfl
theorem rr (a b : ℝ) : a + b + 1 - 2 / 1 = a+b-1 := by ring
variable {p : Parameter} (d : Input p) (x : Plan p)
theorem dist (hd : (model p).accepts d) (i : V p) : d.distance i i = 0 :=
    Nat.eq_zero_of_le_zero ((hd.2.2.1 i i).2 0 rfl)
def use0 (i : V p) := ∑ q, if x.placed 0 q i then (1:Nat) else 0

theorem agree (hd : (model p).accepts d) (y : V p → Nat) :
    (submitted p).feasible d (x,y) ↔ (model p).feasible d x ∧ y = use0 x := by
  have left (t : Fin p.transitions) (q : Q p) (i : V p) := pick
    (fun j => if x.placed j q i then 1 else 0) t.castSucc
  have right (t : Fin p.transitions) (q : Q p) (i : V p) := pick
    (fun j => if x.placed j q i then 1 else 0) t.succ
  simp only [Fin.coe_castSucc, Fin.val_succ] at left right
  have ag (t : T p) (g : Gate p t) : p.gateAt t g.val.1 g.val.2 = true := g.property
  have ae (e : Edge p) : p.adjacent e.val.1 e.val.2 = true := e.property
  unfold submitted
  simp only [dist d hd,not_true_eq_false,not_and,forall_true_left, false_implies,
    ag,ae,if_true,cap,tru,true_and,and_true,left,right]
  simp only [← Nat.cast_inj (R:=ℝ), ← Nat.cast_le (α:=ℝ),Nat.cast_sum,castIf,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero,rr]
  constructor
  · rintro ⟨a,b,c,e,f,g,i,j,h⟩
    refine ⟨⟨fun t q v => ⟨(e t q v).symm,(f t q v).symm⟩,a,b,g,?_,
      fun t u v => ⟨i t u v,j t u v⟩,h⟩,?_⟩
    · exact fun t v => (c t v).trans (c 0 v).symm
    · funext v
      apply Nat.cast_injective (R:=ℝ)
      simpa only [use0,Nat.cast_sum,castIf,Nat.cast_one,Nat.cast_zero] using (c 0 v).symm
  · rintro ⟨⟨m,a,b,g,c,l,h⟩,rfl⟩
    refine ⟨a,b,?_,fun t q i => (m t q i).1.symm,fun t q i => (m t q i).2.symm,
       g,fun t u v => (l t u v).1,fun t u v => (l t u v).2,h⟩
    intro t v
    simp only [use0,Nat.cast_sum,castIf,Nat.cast_one,Nat.cast_zero]
    exact c t v

theorem values (hd : (model p).accepts d) (y : V p → Nat) :
    (submitted p).value d (x,y) = (model p).value d x := by
  have outside (i j k : V p) : k.val ≠ p.physical + (i.val * p.physical + j.val) := by
    exact ne_of_lt (lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))
  have pos (a : ℝ) : 0 - min 0 (0 - a) = max 0 a := by
    rcases le_total 0 a with h|h
    · rw [max_eq_right h,min_eq_right (sub_nonpos.mpr h),sub_sub_cancel]
    · rw [max_eq_left h,min_eq_left (sub_nonneg.mpr h),sub_self]
  unfold submitted model
  simp only [dist d hd,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,V,
    smul_eq_mul,mul_one,outside,if_false,smul_zero,Finset.sum_const_zero,add_zero,castIf,Nat.cast_one,
    Nat.cast_zero,pos,add_assoc]
  congr 3
  · simp only [show p.physical • (0:ℝ) = 0 by simp,add_zero]
    rfl
  congr 1
  · exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun g _ =>
      Finset.sum_congr rfl (fun e _ => mul_comm _ _)))
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun q _ => mul_comm _ _))

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨(x,use0 x),(agree d x hd _).mpr ⟨h,rfl⟩,rfl,values d x hd _⟩
  · intro d hd x h
    exact ⟨x.1,((agree d x.1 hd x.2).mp h).1,rfl,(values d x.1 hd x.2).symm⟩

#print axioms verified
