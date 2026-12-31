import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Rebalance
open WholeReference PlanGraph Classical
open private bit arcSum ceilInteger minCost from WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {p : Parameter} (x : Plan p)

def count (P : Arc p → Prop) : ℕ :=
  ∑ a, if P a ∧ x.selected a = true then 1 else 0

theorem castCount (P : Arc p → Prop) :
    (count x P : ℝ) = arcSum P (fun a => bit (x.selected a)) := by
  unfold count arcSum
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h, bit]

def both (g : Finset (N p)) (a : Arc p) := a.val.1 ∈ g ∧ a.val.2 ∈ g
def rev (a : Arc p) : Arc p := ⟨(a.val.2,a.val.1),a.property.symm⟩
def Mutex : Prop := ∀ a : Arc p, a.val.1 ≠ 0 → a.val.2 ≠ 0 →
    bit (x.selected a) + bit (x.selected (rev a)) ≤ 1

theorem two (h : Mutex x) (g : Finset (N p)) (hz : 0 ∉ g) (ht : g.card = 2) :
    arcSum (both g) (fun a => bit (x.selected a)) ≤ (g.card : ℝ) - 1 := by
  rw [ht]
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp ht
  let a : Arc p := ⟨(i,j),ne⟩
  let b := rev a
  have hab : a ≠ b := fun e => ne (congrArg (fun q : Arc p => q.val.1) e)
  have eq : Finset.univ.filter (both ({i,j} : Finset (N p))) = ({a,b} : Finset (Arc p)) := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,both,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hi,hj⟩
      rcases hi with h1|h1 <;> rcases hj with h2|h2
      · exact False.elim (c.property (h1.trans h2.symm))
      · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
      · exact Or.inr (Subtype.ext (Prod.ext h1 h2))
      · exact False.elim (c.property (h1.trans h2.symm))
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,Or.inr rfl⟩
      · exact ⟨Or.inr rfl,Or.inl rfl⟩
  have hi : i ≠ 0 := fun e => hz (by simp [e])
  have hj : j ≠ 0 := fun e => hz (by simp [e])
  unfold arcSum
  rw [← Finset.sum_filter,eq,Finset.sum_pair hab]
  norm_num
  exact h a hi hj

def picked (s : Finset (J p)) (v : N p) := ∃ i ∈ s, v = i.succ

theorem group (s : Finset (J p)) :
    (fun a : Arc p => picked s a.val.1 ∧ picked s a.val.2) = both (s.image Fin.succ) := by
  funext a
  simp [picked,both,Finset.mem_image,eq_comm]

theorem cut (h : Mutex x) :
    (∀ s : Finset (J p), 2 ≤ s.card →
       count x (fun a => picked s a.val.1 ∧ picked s a.val.2) ≤ s.card-1) ↔
    (∀ g : Finset (N p), 0 ∉ g → 2 < g.card →
      arcSum (both g) (fun a => bit (x.selected a)) ≤ (g.card : ℝ)-1) := by
  have key (s : Finset (J p)) (hs : 2 ≤ s.card) :
      count x (fun a => picked s a.val.1 ∧ picked s a.val.2) ≤ s.card-1 ↔
      arcSum (both (s.image Fin.succ)) (fun a => bit (x.selected a)) ≤
        ((s.image Fin.succ).card : ℝ)-1 := by
    rw [group,← castCount,Finset.card_image_of_injective _ (Fin.succ_injective _)]
    have h1 : 1 ≤ s.card := by omega
    rw [← Nat.cast_le (α := ℝ),Nat.cast_sub h1,Nat.cast_one]
  constructor
  · intro f g hz hg
    let s := Finset.univ.filter (fun i : J p => i.succ ∈ g)
    have he : g = s.image Fin.succ := by
      ext v
      simp only [s,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro hv
        obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr (show v ≠ 0 from fun e => hz (e ▸ hv))
        exact ⟨i,hv,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact hi
    rw [he,Finset.card_image_of_injective _ (Fin.succ_injective _)] at hg
    rw [he]
    exact (key s hg.le).mp (f s hg.le)
  · intro f s hs
    have hz : (0 : N p) ∉ s.image Fin.succ := by simp [Finset.mem_image,Fin.succ_ne_zero]
    have hc := Finset.card_image_of_injective s (Fin.succ_injective _)
    apply (key s hs).mpr
    by_cases eq : (s.image Fin.succ).card=2
    · exact two x h _ hz eq
    · exact f _ hz (by omega)

def mark (a : Arc p) : Nat := if x.selected a then 1 else 0

theorem antiPair : (∀ (i j : J p) (a b : Arc p),
    i ≠ j ∧ a.val = (i.succ,j.succ) ∧ b.val = (j.succ,i.succ) →
        mark x a + mark x b ≤ 1) ↔ Mutex x := by
  have num (a b : Arc p) :
      mark x a + mark x b ≤ 1 ↔ bit (x.selected a)+bit (x.selected b) ≤ 1 := by
    cases ha : x.selected a <;> cases hb : x.selected b <;> norm_num [mark,bit,ha,hb]
  constructor
  · intro f a hi hj
    obtain ⟨i,ei⟩ := Fin.exists_succ_eq.mpr hi
    obtain ⟨j,ej⟩ := Fin.exists_succ_eq.mpr hj
    apply (num _ _).mp
    exact f i j a (rev a) ⟨fun e => a.property (ei.symm.trans ((congrArg Fin.succ e).trans ej)),
      Prod.ext ei.symm ej.symm,Prod.ext ej.symm ei.symm⟩
  · rintro f i j a b ⟨_,ha,hb⟩
    have eq : b = rev a := Subtype.ext (by simp [rev,hb,ha])
    rw [eq,num]
    exact f a (by simp [ha,Fin.succ_ne_zero]) (by simp [ha,Fin.succ_ne_zero])

theorem rounded {r : ℝ} (_hr : 0 ≤ r) (n : ℕ) :
    (r ≤ (n : ℝ) ∧ (n : ℝ) < r+1) ↔ (n : ℝ) = (ceilInteger r : ℝ) := by
  have v : (ceilInteger r : ℝ) - 1 < r ∧ r ≤ ceilInteger r :=
    Classical.epsilon_spec (p:=fun z : ℤ => (z:ℝ)-1 < r ∧ r ≤ z)
      ⟨⌈r⌉,Int.ceil_eq_iff.mp rfl⟩
  have hc := Int.ceil_eq_iff.mpr v
  constructor
  · rintro ⟨a,b⟩
    have q : ⌈r⌉ = (n : ℤ) := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [← hc,q,Int.cast_natCast]
  · intro e
    rw [e]
    constructor <;> linarith

theorem minimum (d : Input p) (ok : (model p).accepts d) :
    sInf {v : ℝ | ∃ a, v = d.distanceCost a} = minCost d := by
  let i : J p := ⟨0,ok.1⟩
  let a : Arc p := ⟨(i.succ,0),Fin.succ_ne_zero i⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ d.distanceCost ⟨a,Finset.mem_univ a⟩
  have hm' : (∃ a,d.distanceCost a=minCost d) ∧ ∀ a,minCost d ≤ d.distanceCost a :=
    Classical.epsilon_spec (p:=fun v : ℝ => (∃ a,d.distanceCost a=v) ∧ ∀ a,v ≤ d.distanceCost a)
      ⟨d.distanceCost m,⟨m,rfl⟩,fun a => hm a (Finset.mem_univ _)⟩
  obtain ⟨j,hj⟩ := hm'.1
  apply IsLeast.csInf_eq
  exact ⟨⟨j,hj.symm⟩,fun _ ⟨i,hi⟩ => hi.symm ▸ hm'.2 i⟩

theorem decCount (P : Arc p → Prop) [DecidablePred P] :
    (∑ a, if P a ∧ x.selected a = true then (1:ℕ) else 0) = count x P := by
  unfold count
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

theorem decBoth (s : Finset (J p)) :
    (∑ a : Arc p, if (∃ i ∈ s,a.val.1=i.succ) ∧ (∃ i ∈ s,a.val.2=i.succ) ∧ x.selected a = true then (1:ℕ) else 0) =
      count x (fun a => picked s a.val.1 ∧ picked s a.val.2) := by
  unfold count picked
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∃ i ∈ s, a.val.1=i.succ <;> simp [h]

theorem decLoad (s : S p) (P : Arc p → Prop) [DecidablePred P] :
    (∑ a, if P a then x.loadOn s a else 0) = arcSum P (x.loadOn s) := by
  unfold arcSum
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

theorem feasibility (d : Input p) (ok : (model p).accepts d) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  have one (P : Arc p → Prop) : count x P = 1 ↔ arcSum P (fun a => bit (x.selected a)) = 1 := by
    rw [← castCount,← Nat.cast_inj (R := ℝ) (m := count x P) (n := 1),Nat.cast_one]
  have pos (i : J p) : 0 ≤ d.tolerance * (d.docks i : ℝ) := mul_nonneg ok.2.2.2.1 (Nat.cast_nonneg _)
  have inc (i : J p) := decCount x (fun a => a.val.2=i.succ)
  have out (i : J p) := decCount x (fun a => a.val.1=i.succ)
  have lin (s : S p) (i : J p) := decLoad x s (fun a => a.val.2=i.succ)
  have lout (s : S p) (i : J p) := decLoad x s (fun a => a.val.1=i.succ)
  dsimp only [submitted]
  simp only [inc,out,lin,lout,decBoth]
  constructor
  · rintro ⟨hi,ho,ct,mu,ld,fl,bn⟩
    have m := (antiPair x).mp mu
    refine ⟨fun i => ⟨(one _).mp (hi i),(one _).mp (ho i)⟩,(cut x m).mp ct,m,ld,?_⟩
    intro s i
    obtain ⟨n,hn,hlt,b⟩ := bn i
    have e := (rounded (pos i) n).mp ⟨hn,hlt⟩
    refine ⟨fl i s,?_⟩
    have bb := b s
    rw [e,Nat.cast_sub (ok.2.1 i),min_comm (d.current i : ℝ),min_comm ((d.docks i : ℝ)-d.current i)] at bb
    exact bb
  · rintro ⟨de,ct,mu,ld,fl⟩
    refine ⟨fun i => (one _).mpr (de i).1,fun i => (one _).mpr (de i).2,
      (cut x mu).mpr ct,(antiPair x).mpr mu,ld,fun i s => (fl s i).1,?_⟩
    intro i
    let r := d.tolerance * (d.docks i : ℝ)
    have e := (rounded (pos i) ⌈r⌉₊).mp ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (pos i)⟩
    refine ⟨⌈r⌉₊,Nat.le_ceil _,Nat.ceil_lt_add_one (pos i),?_⟩
    intro s
    rw [e,Nat.cast_sub (ok.2.1 i),min_comm (d.current i : ℝ),min_comm ((d.docks i : ℝ)-d.current i)]
    exact (fl s i).2

theorem price (d : Input p) (ok : (model p).accepts d) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  rw [minimum d ok]
  rfl

theorem equivalent : ∀ p, Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(feasibility x d ok).mpr hx,rfl,price x d ok⟩
  · intro d ok x hx
    exact ⟨x,(feasibility x d ok).mp hx,rfl,(price x d ok).symm⟩

end
end Rebalance
#print axioms Rebalance.two
#print axioms Rebalance.cut
#print axioms Rebalance.antiPair
#print axioms Rebalance.rounded
#print axioms Rebalance.minimum
#print axioms Rebalance.feasibility
#print axioms Rebalance.price
#print axioms Rebalance.equivalent
