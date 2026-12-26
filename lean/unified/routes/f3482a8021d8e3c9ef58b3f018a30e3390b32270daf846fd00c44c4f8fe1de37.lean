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
set_option maxHeartbeats 2400000
namespace Visits
open WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev bit (b : Bool) : ℝ := if b then 1 else 0
abbrev atPosition {p : Parameter} (x : Plan p) (label : B p) (i : I p) : ℝ :=
  ∑ j, bit (x.attends label i j)
abbrev patientPresent {p : Parameter} (x : Plan p) (label : B p) (j : I p) : ℝ :=
  ∑ i, bit (x.attends label i j)
abbrev served {p : Parameter} (d : Input p) (x : Plan p) (label : B p) (i : I p) : ℝ :=
  ∑ j, bit (x.attends label i j) * d.duration j
abbrev weightedService {p : Parameter} (d : Input p) (x : Plan p) (label : B p) (j : I p) : ℝ :=
  ∑ l, d.idleCost l * bit (x.patientBreak label j l) * d.duration j
abbrev scheduledValue {p : Parameter} (x : Plan p) (i : I p) (v : I p → ℝ) : ℝ :=
  ∑ j, bit (x.assigned i j) * v j


-- Definitional view of the opaque helper expressions.
theorem expose (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (
    (∀ b : B p, (∑ i : B p, if 0 < i.val ∧ i ≤ b then d.idleCost i * x.gap b i else 0) +
      d.overtimeCost * x.overtime b ≤ x.upper ∧ x.complete b 0 = 0 ∧ 0 ≤ x.overtime b) ∧
    (∀ b i : B p, x.appointment i - x.complete b i ≤ x.gap b i ∧ 0 ≤ x.gap b i ∧ 0 ≤ x.complete b i) ∧
    (∀ b (i : I p),
      let service := served d x b i
      let planned := x.appointment i.castSucc
      let prior := x.complete b i.castSucc
      let finish := x.complete b i.succ
      let z := bit (x.branch b i)
      planned + service ≤ finish ∧ prior + service ≤ finish ∧
      finish ≤ planned + service + d.bigM*z ∧ finish ≤ prior + service + d.bigM*(1-z)) ∧
    (∀ b : I p, x.appointment b.castSucc + (∑ i : I p, if b ≤ i then served d x b.castSucc i else 0) -
      d.horizon ≤ x.overtime b.castSucc) ∧
    (∀ b i j, bit (x.attends b i j) ≤ bit (x.assigned i j)) ∧
    (∀ b, (∑ i, atPosition x b i) = (d.showups : ℝ)) ∧
    (∀ (b : B p) (i : I p), (p ≤ b.val+d.showups → b.val ≤ i.val → atPosition x b i = 1) ∧
      (b.val+d.showups < p → i.val < b.val → atPosition x b i = 0)) ∧
    (∀ b j k,
      let w := bit (x.compare b j k)
      let a := patientPresent x b j
      let c := patientPresent x b k
      c - a ≤ w ∧ w ≤ 1-a ∧ w ≤ c ∧
      (p ≤ b.val+d.showups → weightedService d x b k - weightedService d x b j ≤ d.bigM*(1-w)) ∧
      (b.val+d.showups < p → d.duration k - d.duration j ≤ d.bigM*(1-w))) ∧
    (∀ b i (l : I p), bit (x.breakpoint b i l.castSucc) ≤ d.bigM*x.gap b l.castSucc ∧
      (∑ k : I p, if i ≤ k ∧ k < l then x.gap b k.castSucc else 0) ≤ d.horizon*(1-bit (x.breakpoint b i l.castSucc))) ∧
    (∀ b i, (∑ l : B p, if l.val < i.val then bit (x.breakpoint b i l) else 0) = 0 ∧
      (∑ l : B p, if i.val ≤ l.val then bit (x.breakpoint b i l) else 0) = 1) ∧
    (∀ b i j l, -1 + bit (x.assigned i j) + bit (x.breakpoint b i l) ≤ bit (x.patientBreak b j l)) ∧
    (∀ i l : I p, l < i →
      let allowance := scheduledValue x i d.waitBound
      let difference := x.appointment l.castSucc - x.appointment i.castSucc
      (i.val-l.val+1 ≤ d.showups →
       difference + (∑ h : I p, if l ≤ h ∧ h < i then scheduledValue x h d.duration else 0) ≤ allowance) ∧
      (d.showups < i.val-l.val+1 → difference + ((d.showups : ℝ)-1)*x.threshold i l +
        (∑ h : I p, if l ≤ h ∧ h < i then x.remainder i l h else 0) ≤ allowance)) ∧
    (∀ i l h, scheduledValue x h d.duration ≤ x.threshold i l + x.remainder i l h ∧
      0 ≤ x.threshold i l ∧ 0 ≤ x.remainder i l h) ∧
    (∀ i, (∑ j, bit (x.assigned i j)) = 1) ∧ (∀ j, (∑ i, bit (x.assigned i j)) = 1) ∧
    (∀ b j, (∑ l, bit (x.patientBreak b j l)) = 1) ∧ x.appointment 0 = 0 ∧
    x.appointment (Fin.last _) = d.horizon ∧ (∀ i, 0 ≤ x.appointment i)
  ) := Iff.rfl

def active (d : GInput p) (i l : I p) := l.val < i.val ∧ i.val ≥ l.val + d.showups
def normalize (d : GInput p) (x : GPlan p) : GPlan p :=
  { x with threshold := fun i l => if active d i l then x.threshold i l else 0
           remainder := fun i l => if active d i l then x.remainder i l else fun _ => 0 }
def expand (d : GInput p) (x : GPlan p) : GPlan p :=
  { x with threshold := fun i l => if active d i l then x.threshold i l else 0
           remainder := fun i l => if active d i l then x.remainder i l else
             fun r => scheduledValue x r d.duration }
theorem swap (a : ℝ) (b : Bool) : a * (if b then (1:ℝ) else 0) = bit b * a :=
  mul_comm _ _
theorem weighted (d : GInput p) (x : GPlan p) (b : B p) (j : I p) :
    d.duration j * (∑ l, d.idleCost l * bit (x.patientBreak b j l)) =
    weightedService d x b j := by
  rw [mul_comm,Finset.sum_mul]

set_option pp.proofs false
theorem keep (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d (expand d x) := by
  rw [expose]
  obtain ⟨r,c,ap,ns,att,full,none',co,lo,hi,g,ov,z,o,br,pt,pr,cc,wh,wl,w1,aux,w2,cost⟩ := hx
  simp only [swap] at lo hi ov w1 w2 aux
  simp only [expand]
  refine ⟨fun b => ⟨cost b,(co b).1,(ov b).1⟩,
    fun b i => ⟨(g b i).2,(g b i).1,(co b).2 i⟩,?_,?_,att,ns,?_,?_,br,?_,?_,?_,?_,r,c,pt,ap⟩
  · intro b i
    obtain ⟨l1,l2⟩ := lo b i
    obtain ⟨h1,h2⟩ := hi b i
    refine ⟨le_sub_iff_add_le.mp l1,le_sub_iff_add_le.mp l2,?_,?_⟩
    · have a := sub_le_iff_le_add.mp h1
      rw [add_right_comm,mul_comm _ d.bigM] at a
      exact a
    · have a := sub_le_iff_le_add.mp h2
      rw [add_right_comm] at a
      exact a
  · exact fun b => (ov b.castSucc).2 b.isLt
  · exact fun b i => ⟨fun u v => full b i ⟨not_lt.mpr u,v⟩,
      fun u v => none' b i ⟨u,v⟩⟩
  · intro b j k
    obtain ⟨a,e,f⟩ := cc b j k
    refine ⟨f,a,e,?_,wl b j k⟩
    intro hb
    have m := wh b j k (not_lt.mpr hb)
    change d.duration k * (∑ l, d.idleCost l * bit (x.patientBreak b k l)) -
        d.duration j * (∑ l, d.idleCost l * bit (x.patientBreak b j l)) ≤ _ at m
    rw [weighted,weighted] at m
    exact m
  · intro b i
    constructor
    · apply Finset.sum_eq_zero
      intro l _
      split
      · next t => exact z b i l t
      · rfl
    · refine Eq.trans (Finset.sum_congr rfl ?_) (o b i)
      intro l _
      split
      · rfl
      · next t => exact (z b i l (lt_of_not_ge t)).symm
  · intro b i j l
    have e := (abs_le.mp (pr b i j l)).1
    have w {a b c : ℝ} (u : -(1-a) ≤ b-c) : -1+a+c ≤ b := by linarith
    exact w e
  · intro i l lt
    have v : l.val < i.val := lt
    constructor
    · intro u
      have a := w1 i l ⟨v,by omega⟩
      rw [add_sub_right_comm] at a
      exact a
    · intro u
      have e : active d i l := ⟨v,by omega⟩
      have a := w2 i l e
      rw [add_sub_right_comm,add_sub_right_comm] at a
      simp only [if_pos e]
      exact a
  · intro i l k
    by_cases e : active d i l
    · have a := aux i l
      have use : l.val < i.val ∧ i.val ≥ l.val+d.showups := e
      rw [if_pos use] at a
      simp only [if_pos e]
      exact ⟨(a.2 k).2,a.1,(a.2 k).1⟩
    · simp only [if_neg e,zero_add,le_refl,true_and]
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg _ (hd.2.2.2.2.2.2 j).1
      unfold bit
      split <;> norm_num
theorem split_sum (i : I p) (f : B p → ℝ) :
    (∑ l, if l.val < i.val then f l else 0) +
    (∑ l, if i.val ≤ l.val then f l else 0) = ∑ l, f l := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rcases lt_or_ge l.val i.val with h|h
  · simp [h,not_le.mpr h]
  · simp [h,not_lt.mpr h]

theorem numbers (f : B p → Bool) (i : I p)
    (h : (∑ l, if l.val < i.val then bit (f l) else 0) = 0)
    (h1 : (∑ l, if i.val ≤ l.val then bit (f l) else 0) = 1) :
    (∀ l, l.val < i.val → bit (f l) = 0) ∧ (∑ l, bit (f l)) = 1 := by
  constructor
  · intro l hl
    have n (k : B p) : 0 ≤ bit (f k) := by unfold bit; split <;> norm_num
    have u := Finset.single_le_sum (f := fun k : B p => if k.val < i.val then bit (f k) else 0)
      (s := Finset.univ) (fun k _ => by dsimp only; split; exact n _; exact le_rfl) (Finset.mem_univ l)
    dsimp only at u
    rw [if_pos hl,h] at u
    exact le_antisymm u (n _)
  · rw [← split_sum i,h,h1,zero_add]

theorem link (f g : B p → Bool) (a : Bool)
    (hf : (∑ l, bit (f l)) = 1) (hg : (∑ l, bit (g l)) = 1)
    (hl : ∀ l, -1 + bit a + bit (f l) ≤ bit (g l)) (k : B p) :
    |bit (g k) - bit (f k)| ≤ 1 - bit a := by
  cases a with
  | false => cases ex : f k <;> cases ey : g k <;> norm_num [bit]
  | true =>
    have le (i : B p) : bit (f i) ≤ bit (g i) := by
      simpa [bit] using hl i
    have eq : bit (g k) = bit (f k) := by
      apply le_antisymm _ (le k)
      by_contra dark
      have strict := Finset.sum_lt_sum (s := Finset.univ)
        (f := fun j => bit (f j)) (g := fun j => bit (g j))
        (fun i _ => le i) ⟨k,Finset.mem_univ _,lt_of_not_ge dark⟩
      rw [hf,hg] at strict
      exact (lt_irrefl _) strict
    rw [eq,sub_self,abs_zero]
    simp [bit]

theorem reverse (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : (gold p).feasible d x) : (submitted p).feasible d (normalize d x) := by
  rw [expose] at hx
  obtain ⟨cost,g,comp,over,att,ns,sel,cmp,br,bp,linkage,wait,supp,r,c,pt,ap⟩ := hx
  have broken := fun b i =>
    numbers (x.breakpoint b i) i (bp b i).1 (bp b i).2
  simp only [submitted,normalize,swap]
  refine ⟨r,c,ap,ns,att,?_,?_,?_,?_,?_,?_,?_,?_,?_,br,pt,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun b i u => (sel b i).1 (le_of_not_gt u.1) u.2
  · exact fun b i u => (sel b i).2 u.1 u.2
  · exact fun b => ⟨(cost b).2.1,fun i => (g b i).2.2⟩
  · exact fun b i => ⟨le_sub_iff_add_le.mpr (comp b i).1,
        le_sub_iff_add_le.mpr (comp b i).2.1⟩
  · intro b i
    have a := (comp b i).2.2.1
    have e := (comp b i).2.2.2
    constructor
    · apply sub_le_iff_le_add.mpr
      rw [add_right_comm,mul_comm _ d.bigM]
      exact a
    · apply sub_le_iff_le_add.mpr
      rw [add_right_comm]
      exact e
  · exact fun b i => ⟨(g b i).2.1,(g b i).1⟩
  · exact fun b => ⟨(cost b).2.2,fun u => over ⟨b.val,u⟩⟩
  · exact fun b i => (broken b i).1
  · exact fun b i => (broken b i).2
  · exact fun b i j => link _ _ (x.assigned i j) (broken b i).2 (pt b j) (linkage b i j)
  · exact fun b j k => ⟨(cmp b j k).2.1,(cmp b j k).2.2.1,(cmp b j k).1⟩
  · intro b j k u
    have e := (cmp b j k).2.2.2.1 (le_of_not_gt u)
    rw [← weighted,← weighted] at e
    simp only [swap] at e
    exact e
  · exact fun b j k => (cmp b j k).2.2.2.2
  · intro i l u
    rw [add_sub_right_comm]
    exact (wait i l u.1).1 (by omega)
  · intro i l
    by_cases e : active d i l
    · have z := (supp i l i).2.1
      have use : l.val < i.val ∧ i.val ≥ l.val+d.showups := e
      rw [if_pos use]
      simp only [if_pos e]
      exact ⟨z,fun k => ⟨(supp i l k).2.2,(supp i l k).1⟩⟩
    · have use : ¬ (l.val < i.val ∧ i.val ≥ l.val+d.showups) := e
      rw [if_neg use]
      simp only [if_neg e,implies_true,and_self]
  · intro i l u
    have e : active d i l := u
    simp only [if_pos e]
    rw [add_sub_right_comm,add_sub_right_comm]
    exact (wait i l u.1).2 (by omega)
  · exact fun b => (cost b).1

theorem roundTrip (d : GInput p) (x : GPlan p) :
    normalize d (expand d x) = normalize d x := by
  unfold normalize expand
  congr 1
  · funext i l
    split <;> simp_all
  · funext i l
    split <;> simp_all

theorem idempotent (d : GInput p) (x : GPlan p) :
    normalize d (normalize d x) = normalize d x := by
  unfold normalize
  congr 1
  · funext i l
    split <;> simp_all
  · funext i l
    split <;> simp_all
end Visits
theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with observe := fun d x => Visits.normalize d ((gold p).observe d x)}
    {submitted p with observe := fun d x => Visits.normalize d ((submitted p).observe d x)} := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨_,Visits.reverse d h x hx,Visits.idempotent d x,rfl⟩
  · exact fun d h x hx => ⟨_,Visits.keep d h x hx,Visits.roundTrip d x,rfl⟩
end
#print axioms effective

theorem normalizedBoth (p : GParam) : PlanGraph.Equivalent
    {gold p with observe := fun d x => Visits.normalize d ((gold p).observe d x)}
    {submitted p with observe := fun d x => Visits.normalize d ((submitted p).observe d x)}
    := effective p
#print axioms normalizedBoth

#check normalizedBoth

#check effective
#check normalizedBoth
