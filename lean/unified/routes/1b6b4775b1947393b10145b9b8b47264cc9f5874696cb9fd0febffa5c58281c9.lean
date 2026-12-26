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
namespace Quay
set_option maxHeartbeats 4200000
variable {p : GParam}
def canon (x : GPlan p) : GPlan p :=
 {x with before := fun i j => if i=j then false else x.before i j,
         left := fun i j => if i=j then false else x.left i j}
def actual (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := fun d x => canon x}
theorem bounded (b : Bool) (m y : ℝ) :
  ((if b then y else 0) ≤ m*bit b ∧ y-(1-bit b)*m ≤ (if b then y else 0)) ↔ y ≤ m := by
  cases b <;> simp [bit,sub_nonpos]
theorem assignment (a b : Bool) (P : Prop) [Decidable P] :
    bit a ≤ bit b * (if P then 1 else 0) ↔ (a=true → P ∧ b=true) := by
  by_cases h : P <;> cases a <;> cases b <;> norm_num [bit,h]
theorem occupancy {A B : ℕ} (f : Fin A → Fin B) :
    ((∀ s, (∑ g, if f g = s then (1:ℝ) else 0) ≤ 1) ∧
      ∀ g h, g < h → f g ≤ f h) ↔ StrictMono f := by
  constructor
  · rintro ⟨unique,ord⟩ i j lt
    apply lt_of_le_of_ne (ord i j lt)
    intro eq
    have sub : ({i,j} : Finset (Fin A)) ⊆ Finset.univ := Finset.subset_univ _
    have lim := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun g => if f g = f j then (1:ℝ) else 0) sub
      (by intro i _ _; dsimp only;split <;> norm_num)
    have h := le_trans lim (unique (f j))
    have ne := ne_of_lt lt
    rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton] at h
    norm_num [eq] at h
  · intro h
    refine ⟨?_,fun i j ij => (h ij).le⟩
    intro s
    by_cases e : ∃ i, f i = s
    · obtain ⟨i,rfl⟩ := e
      simp [h.injective.eq_iff]
    · have none : ∀ i, f i ≠ s := fun i k => e ⟨i,k⟩
      simp [none]
theorem interval {n : ℕ} (a b : Fin n) (ab : a ≤ b) :
    (a.val:ℝ)+1 + (∑ t : Fin n, if a.val ≤ t.val ∧ t.val ≤ b.val then (1:ℝ) else 0) ≤ (b.val:ℝ)+2 := by
  let S := Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val ≤ b.val
  have card : S.card ≤ b.val+1-a.val := by
    have h : S.image Fin.val ⊆ Finset.Icc a.val b.val := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hs).2
    have c := Finset.card_le_card h
    rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at c
    exact c
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change (a.val:ℝ)+1+S.card ≤ (b.val:ℝ)+2
  norm_cast
  omega
theorem combine (d : GInput p) (x : GPlan p) (k : Ship p) (s : Pos p) (t : Period p) :
    ((x.begin k).val:ℝ)+1 ≤ (t.val+1:ℝ)*bit (present d x k s t) +
      p.periods*(1-bit (present d x k s t)) ∧
    (t.val+2:ℝ)*bit (present d x k s t) ≤ ((x.finish k).val:ℝ)+2 := by
  by_cases h : present d x k s t=true
  · simp only [bit,h,if_true,mul_one,sub_self,mul_zero,add_zero]
    simp [present] at h
    have a : (x.begin k).val ≤ t.val := h.2.2.1
    have b : t.val ≤ (x.finish k).val := h.2.2.2
    constructor <;> norm_cast <;> omega
  · simp only [bit,h,ite_false,mul_zero,sub_zero,mul_one,zero_add]
    constructor <;> norm_cast <;> omega
theorem live (d : GInput p) (x : GPlan p) (k : Ship p) (s : Pos p) (t : Period p) :
    (present d x k s t = true) ↔
    ((s.val ≥ (x.berthStart k).val ∧ s.val < (x.berthStart k).val+d.length k) ∧
      (t.val ≥ (x.begin k).val ∧ t.val ≤ (x.finish k).val)) := by
  simp only [present,decide_eq_true_eq,and_assoc];rfl
theorem sw (x : GPlan p) (s : Pos p) (t : Period p) :
    siteWork x s t = ∑ g, x.productivity t g * bit (x.operating g s t) := by
  apply Finset.sum_congr rfl
  intro g _
  cases e : x.operating g s t <;> simp [operation,bit,e]
theorem hd (d : GInput p) (x : GPlan p) (k : Ship p) (s : Pos p) (t : Period p) :
    handled d x k s t = siteWork x s t * bit (present d x k s t) := by
  cases e : present d x k s t <;> simp [handled,bit,e]
theorem cargoRows (d : GInput p) (x : GPlan p) :
    cargo d x ↔ (∀ _ : Ship p, ∀ s t, siteWork x s t ≤ d.bigM) ∧
      (∀ k s, required d x k s ≤ ∑ t,handled d x k s t) ∧
      (∀ k s t, 0 ≤ backlog d x k s t) ∧
      (∀ t s,(∑ g,bit (x.operating g s t)) ≤ ∑ k,backlog d x k s t) := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun k s t => (bounded (present d x k s t) _ _).mp (b k s t).2,
      fun k s => (a k s).2,fun k s t => (b k s t).1,fun t s => c s t⟩
  · rintro ⟨z,a,b,c⟩
    refine ⟨?_,fun k s t => ⟨b k s t,(bounded _ _ _).mpr (z k s t)⟩,fun s t => c t s⟩
    intro k s
    have e := b k s ⟨0,Nat.zero_lt_of_lt (x.begin k).isLt⟩
    have hi (i : Period p) : ¬ i < (⟨0,Nat.zero_lt_of_lt (x.begin k).isLt⟩ : Period p) := Nat.not_lt_zero i.val
    exact ⟨by simpa [backlog,hi] using e,a k s⟩
theorem along (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (submitted p).feasible d x ∧ canon x = x := by
  obtain ⟨⟨box,adj⟩,⟨ord,res,op,w,tot⟩,c⟩ := h
  have clean : canon x = x := by
    have u : (fun i j => if i=j then false else x.before i j) = x.before := by
      funext i j;split
      · subst j;exact (box i).2.2.2.2.1.symm
      · rfl
    have v : (fun i j => if i=j then false else x.left i j) = x.left := by
      funext i j;split
      · subst j;exact (box i).2.2.2.2.2.symm
      · rfl
    simp only [canon,u,v]
  refine ⟨?_,clean⟩
  rw [cargoRows] at c
  have liveT := combine d x
  simp only [backlog,required,hd,sw,bit,live] at c liveT
  refine ⟨fun k => ⟨(box k).1,(box k).2.1⟩,fun k l h => (adj k l h.1).2.2.2.1 h.2,
    ?_,fun k => (box k).2.2.1,fun k => ⟨(box k).2.2.2.1,interval _ _ (box k).2.2.2.1⟩,
    ?_,?_,fun g h t gh => (ord g h t gh).le,?_,fun g t => (res g t).1,
    fun i g t => (res g t).2.1 i,w,liveT,?_,tot,?_,?_,c⟩
  · intro k l ne
    obtain ⟨a,b,e,_⟩ := adj k l ne
    exact ⟨by rw [← add_assoc];exact a,b,e⟩
  · rintro k l t u ⟨ne,g,h⟩ ⟨⟨_,a⟩,b,_⟩
    have z := (adj k l ne).2.2.2.2 h
    omega
  · intro t
    exact ((occupancy (fun g => x.location g t)).mpr (fun _ _ gh => ord _ _ t gh)).1
  · intro g t s
    exact ⟨(assignment _ _ _).mpr (op g s t).1,(op g s t).2.1⟩
  · intro g t
    exact ⟨(res g t).2.2.1,(res g t).2.2.2.1⟩
  · intro g t
    obtain ⟨_,_,_,_,_,z,a,b⟩ := res g t
    exact ⟨z,a,by rw [mul_comm];exact b⟩
  · intro g t s
    exact (bounded (x.operating g s t) _ _).mp (op g s t).2.2
theorem back (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (gold p).feasible d (canon x) := by
  obtain ⟨box,left,sep,rel,span,order,occ,ord,op,avail,staff,w,_,tr,tot,perf,bl,c⟩ := h
  have cg : cargo d x := by
    rw [cargoRows]
    simp only [backlog,required,hd,sw,bit,live]
    exact c
  have full : resources d x := by
    refine ⟨?_,?_,?_,w,tot⟩
    · intro g j t lt
      exact (occupancy (fun a => x.location a t)).mp ⟨occ t,fun i k h => ord i k t h⟩ lt
    · intro g t
      obtain ⟨z,a,b⟩ := perf g t
      refine ⟨avail g t,fun i => staff i g t,(tr g t).1,(tr g t).2,?_,z,a,?_⟩
      · apply le_trans _ (tr g t).1
        apply Finset.sum_nonneg
        intro i _
        split <;> norm_num
      · rw [mul_comm];exact b
    · intro g s t
      exact ⟨(assignment _ _ _).mp (op g t s).1,(op g t s).2,(bounded _ _ _).mpr (bl g t s)⟩
  refine ⟨⟨?_,?_⟩,full,cg⟩
  · intro k
    exact ⟨(box k).1,(box k).2,rel k,(span k).1,by simp [canon],by simp [canon]⟩
  · intro k l ne
    simp only [canon,ne,Ne.symm ne,ite_false]
    obtain ⟨a,b,e⟩ := sep k l ne
    refine ⟨?_,b,e,fun q => left k l ⟨ne,q⟩,?_⟩
    · rw [add_assoc (bit (x.before k l)+bit (x.before l k))]
      exact a
    · intro q
      apply lt_of_not_ge
      intro g
      exact order k l (x.finish k) (x.begin l) ⟨ne,g,q⟩ ⟨⟨(span k).1,le_rfl⟩,le_rfl,(span l).1⟩
end Quay
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (Quay.actual p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(Quay.along d x h).1,(Quay.along d x h).2,rfl⟩
  · exact fun d _ x h => ⟨Quay.canon x,Quay.back d x h,rfl,rfl⟩
end
#print axioms Quay.occupancy
#print axioms Quay.interval
#print axioms Quay.along
#print axioms Quay.back
#print axioms fullClaim

#check Quay.occupancy
#check Quay.interval
#check Quay.along
#check Quay.back
#check fullClaim
