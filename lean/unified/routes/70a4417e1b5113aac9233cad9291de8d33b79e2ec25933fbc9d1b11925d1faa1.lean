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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open scoped BigOperators
namespace Rescue
open WholeReference
variable {p : GParam}
def fees (d : GInput p) : Prop :=
  (∀ j, 0 ≤ d.holding j) ∧ (∀ n j, 0 ≤ d.productionCost n j) ∧
  (∀ n i j, 0 ≤ d.freight n i j) ∧ (∀ i, 0 ≤ d.shortageCost i) ∧
  (∀ l, 0 ≤ d.activateCost l)
def flag (b : Bool) : ℕ := if b then 1 else 0

def cost (d : GInput p) (x : GPlan p) (n : N p) : ℝ :=
  (∑ j, (d.holding j * x.inventory n j + d.productionCost n j * x.production n j)) +
    (∑ i, ∑ j, d.freight n i j * x.shipment n i j) +
    ((∑ i, d.shortageCost i * x.shortage n i) +
    ∑ l, d.activateCost l * flag (x.activated n l))

theorem nonneg (d : GInput p) (hd : fees d) (x : GPlan p) (hx : (gold p).feasible d x) :
    ∀ i, 0 ≤ cost d x i := by
  intro n
  obtain ⟨f,g,h,m,u⟩ := hd
  refine add_nonneg (add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_))
    (add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_))
  · intro j _
    exact add_nonneg (mul_nonneg (f j) (hx.2.1 n j).2.2.2.1)
      (mul_nonneg (g n j) (hx.2.1 n j).2.2.2.2.2)
  · exact fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (h n i j) (hx.2.2.1 n i j)
  · exact fun i _ => mul_nonneg (m i) (hx.1 n i).2
  · exact fun l _ => mul_nonneg (u l) (Nat.cast_nonneg _)

def weight (d : GInput p) : ℕ → N p → ℝ
  | 0, _ => 1
  | n+1, i => (d.parent i).elim 1 (fun j => d.conditionalProb i * weight d n j)

theorem weightsUnique (d : GInput p) (f : ℕ → N p → ℝ)
    (init : ∀ i, f 0 i = 1)
    (step : ∀ n i, f (n+1) i =
      (d.parent i).elim 1 (fun j => d.conditionalProb i * f n j)) : f = weight d := by
  funext n i
  induction n generalizing i with
  | zero => exact init i
  | succ n ih => rw [step,weight]; simp_rw [ih]

theorem separate (d : GInput p) (x : GPlan p) (f : ℕ → N p → ℝ)
    (init : ∀ i, f 0 i = 1)
    (step : ∀ n i, f (n+1) i =
      (d.parent i).elim 1 (fun j => d.conditionalProb i * f n j)) :
    (∑ n, f p.descendants n *
       ((∑ j, (d.holding j * x.inventory n j + d.productionCost n j * x.production n j +
        ∑ i, d.freight n i j * x.shipment n i j)) + (∑ i, d.shortageCost i * x.shortage n i) +
        ∑ l, (if x.activated n l then (1:ℝ) else 0) * d.activateCost l)) =
    ∑ n, weight d p.descendants n * cost d x n := by
  rw [weightsUnique d f init step]
  apply Finset.sum_congr rfl
  intro n _
  unfold cost
  rw [Finset.sum_add_distrib (s:=Finset.univ) (f:=fun j => d.holding j * x.inventory n j + d.productionCost n j * x.production n j)
       (g:=fun j => ∑ i, d.freight n i j * x.shipment n i j),
       Finset.sum_comm (f:=fun j i => d.freight n i j * x.shipment n i j)]
  have e (l : L p) : (if x.activated n l then (1:ℝ) else 0) * d.activateCost l =
      d.activateCost l * flag (x.activated n l) := by
    cases t : x.activated n l <;> simp [flag]
  simp_rw [e]
  ring

theorem identity (d : GInput p) (x : GPlan p) : (gold p).value d x =
    ∑ n, weight d p.descendants n * cost d x n := by
  unfold gold WholeReference.model
  dsimp only
  apply separate d x
  · exact fun _ => rfl
  · exact fun _ _ => rfl

theorem descent (d : GInput p) (hd : (gold p).accepts d) (a i : N p)
    (hp : d.parent i = some a) : a.val < i.val ∧ 0 ≤ d.conditionalProb i := by
  have hn : i ≠ 0 := fun he => by rw [he,hd.1] at hp; cases hp
  obtain ⟨j,e,hj,hq⟩ := hd.2.1 i hn
  rw [hp] at e
  cases e
  exact ⟨hj,hq⟩

theorem stable (d : GInput p) (hd : (gold p).accepts d)
    (k : ℕ) (i : N p) (hi : i.val ≤ k) : weight d (k+1) i = weight d k i := by
  induction k generalizing i with
  | zero =>
    have z : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    rw [z,weight,weight,hd.1]
    rfl
  | succ k ih =>
    conv => lhs; rw [weight]
    conv => rhs; rw [weight]
    cases e : d.parent i with
    | none => rfl
    | some j =>
      have h := (descent d hd j i e).1
      exact congrArg (d.conditionalProb i * ·) (ih j (by omega))

def nextCost (d : GInput p) (q : N p → ℝ) (i : N p) : ℝ :=
  ∑ j, if d.parent j = some i then d.conditionalProb j * q j else 0

def total (d : GInput p) (x : GPlan p) : ℕ → N p → ℝ
 | 0, _ => 0
 | k+1, i => cost d x i + nextCost d (total d x k) i

theorem total_pos (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : ∀ i, 0 ≤ cost d x i) (k : ℕ) (i : N p) : 0 ≤ total d x k i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    rw [total]
    refine add_nonneg (hx i) (Finset.sum_nonneg ?_)
    intro j _
    split
    · next e => exact mul_nonneg (descent d hd _ _ e).2 (ih j)
    · exact le_rfl

theorem recurs (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (k : ℕ)
    (i : N p) (hi : p.descendants < k + i.val) :
    total d x k i = cost d x i + nextCost d (total d x k) i := by
  induction k generalizing i with
  | zero => have := i.isLt; omega
  | succ k ih =>
    conv => lhs; rw [total]
    apply congrArg (cost d x i + ·)
    apply Finset.sum_congr rfl
    intro j _
    split
    · next e =>
      have h := (descent d hd _ _ e).1
      rw [ih j (by omega)]
      rfl
    · rfl

theorem telescope (d : GInput p) (hd : (gold p).accepts d) (q : N p → ℝ) :
    (∑ i, weight d p.descendants i * nextCost d q i) =
      ∑ j, (weight d p.descendants j * q j - (if d.parent j = none then q j else 0)) := by
  unfold nextCost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv => rhs; rw [← stable d hd p.descendants j (Nat.le_of_lt_succ j.isLt), weight]
  cases h : d.parent j with
  | none => simp [Option.elim]
  | some l =>
    simp [Option.elim, mul_ite, mul_assoc, mul_left_comm, mul_comm]

theorem costEq (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (q : N p → ℝ)
    (eq : ∀ i, q i = cost d x i + nextCost d q i) :
    (gold p).value d x = (submitted p).value d (x,q) := by
  rw [identity]
  have h : (∑ i, weight d p.descendants i * q i) =
      ∑ i, weight d p.descendants i * (cost d x i + nextCost d q i) :=
    Finset.sum_congr rfl (fun i _ => congrArg (weight d p.descendants i * ·) (eq i))
  simp_rw [mul_add,Finset.sum_add_distrib,telescope d hd q,Finset.sum_sub_distrib] at h
  exact (eq_of_sub_eq_zero (by linarith : (∑ n, weight d p.descendants n * cost d x n) -
      (∑ j, if d.parent j = none then q j else 0) = 0))


def flagR (b : Bool) : ℝ := if b then 1 else 0
theorem castFlag (b : Bool) : (flag b : ℝ) = flagR b := by
  cases b <;> norm_num [flag,flagR]
theorem sameOne {α : Type} [Fintype α] (m : α → Bool) :
    (∑ a, flag (m a)) ≤ 1 ↔ (∑ a, flagR (m a)) ≤ 1 := by
  have q : ((∑ a, flag (m a) : ℕ):ℝ) = ∑ a, flagR (m a) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => castFlag _)
  rw [← q]
  norm_cast
theorem sameBit (a b : Bool) : flag a ≤ flag b ↔ flagR a ≤ flagR b := by
  cases a <;> cases b <;> norm_num [flag,flagR]
theorem expEq (d : GInput p) (x : GPlan p) (n : N p) (j : J p) :
    (∑ l, d.expansion j l * (flag (x.activated n l):ℝ)) =
    ∑ l, d.expansion j l * flagR (x.activated n l) := by
  simp_rw [castFlag]

theorem forward (d : GInput p) (x : GPlan p) (q : N p → ℝ)
    (hx : (gold p).feasible d x) (pos : ∀ n, 0 ≤ q n)
    (eq : ∀ i, q i = cost d x i + nextCost d q i) :
    (submitted p).feasible d (x,q) := by
  obtain ⟨cover,store,ship,cap,step⟩ := hx
  refine ⟨⟨fun n j => (store n j).2.2.2,ship,fun n i => (cover n i).2,pos⟩,?_,?_,?_,
          fun n j => (store n j).2.1,fun n i => (cover n i).1,?_,?_,eq⟩
  · intro n j hn
    obtain ⟨a,_,b,_⟩ := store n j
    rw [hn] at a b
    exact ⟨a.trans (by simp [Option.elim]; ring),b⟩
  · intro a n j hn
    have z := (store n j).1
    rw [hn] at z
    exact z.trans (by simp [Option.elim]; ring)
  · intro a n j hn
    have z := (store n j).2.2.1
    rw [hn] at z
    exact z.trans (congrArg (x.capacity a j + ·) (expEq d x a j).symm)
  · exact fun n => (sameOne (x.activated n)).mpr (cap n)
  · exact fun a n l hn => (sameBit _ _).mpr (step n a l hn)

theorem reverse (d : GInput p) (x : GPlan p) (q : N p → ℝ)
    (hy : (submitted p).feasible d (x,q)) :
    (gold p).feasible d x ∧ (∀ i, q i = cost d x i + nextCost d q i) := by
  obtain ⟨⟨nn,ship,short,_⟩,root,carry,expand,lim,cover,cap,persist,eq⟩ := hy
  refine ⟨⟨fun n i => ⟨cover n i,short n i⟩,?_,ship,?_,?_⟩,eq⟩
  · intro n j
    refine ⟨?_,lim n j,?_,nn n j⟩
    · cases e : d.parent n with
      | none => exact (root n j e).1.trans (by simp [Option.elim]; ring)
      | some a => exact (carry a n j e).trans (by simp [Option.elim]; ring)
    · cases e : d.parent n with
      | none => exact (root n j e).2
      | some a => exact (expand a n j e).trans (congrArg (x.capacity a j + ·) (expEq d x a j))
  · exact fun n => (sameOne (x.activated n)).mp (cap n)
  · exact fun n a l e => (sameBit _ _).mp (persist a n l e)
end Rescue

open Rescue

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ fees d}
    (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    let q := total d x (p.descendants+1)
    have pos := total_pos d hd.1 x (nonneg d hd.2 x hx) (p.descendants+1)
    have eq := fun i => recurs d hd.1 x (p.descendants+1) i (by omega)
    exact ⟨(x,q),forward d x q hx pos eq,rfl,(costEq d hd.1 x q eq).symm⟩
  · rintro d hd ⟨x,q⟩ hy
    obtain ⟨hx,eq⟩ := Rescue.reverse d x q hy
    exact ⟨x,hx,rfl,costEq d hd.1 x q eq⟩
end
#print axioms Rescue.telescope
#print axioms Rescue.costEq
#print axioms effective



#check effective

#check Rescue.telescope
#check Rescue.costEq
#check effective
