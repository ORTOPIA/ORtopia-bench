import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Powerset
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
-- import Mathlib.Data.Fin.Tuple.Sort
-- import Mathlib.Data.Fintype.Powerset
open BoundaryVariants
open scoped BigOperators
namespace Airline
variable {p : GParam} (d : Input p)
def rev (s : Offer p) := ∑ j in s, d.fare j*d.chance s j
theorem revEq (s : Offer p) : rev d s = income d s :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _
abbrev Keep (s : Offer p) := ¬ ∃ a : Offer p → ℝ,
  ((∀ u, 0 ≤ a u) ∧ ∑ u, a u=1) ∧
    let q := ∑ u,a u * probability d u
    let r := ∑ u,a u * rev d u
    (q ≤ probability d s ∧ rev d s < r) ∨ (q < probability d s ∧ rev d s ≤ r)
theorem keepEq (s : Offer p) : Keep d s ↔ nondominated d s := by
  simp only [Keep,nondominated,revEq,and_assoc]
abbrev count := ∑ s : Offer p, if Keep d s then (1:ℕ) else 0
abbrev IDX := Fin (count d)
abbrev Table (p : GParam) := Fin (p.periods+1) → Fin (p.seats+1) → ℝ
abbrev Pick := Fin p.periods → Fin p.seats → IDX d
def pack (f : IDX d → Offer p) (a : Pick d) (v : Table p) :
    (submitted p).Raw d := (f,a,v)
abbrev Numbered (f : IDX d → Offer p) :=
    (∀ i,Keep d (f i)) ∧ (∀ i j,f i=f j → i=j) ∧ ∀ s,Keep d s → ∃ i,f i=s
abbrev Sorted (f : IDX d → Offer p) :=
    ∀ i j, j.val=i.val+1 → probability d (f i) ≤ probability d (f j) ∧
      rev d (f i) ≤ rev d (f j)
def offers : Finset (Offer p) := Finset.univ.filter (Keep d)
theorem size : (offers d).card = count d := by
  unfold offers count
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
theorem listed : ∃ f : IDX d → Offer p, Numbered d f ∧ Sorted d f := by
  have e : Fintype.card (offers d) = count d := by simpa using size d
  let u := (Fintype.equivFinOfCardEq e).symm
  let φ := fun i => probability d (u i).val
  let q := (Tuple.sort φ).trans u
  let f := fun i => (q i).val
  have mem (i : IDX d) : Keep d (f i) := (Finset.mem_filter.mp (q i).property).2
  refine ⟨f,⟨mem,fun i j h => q.injective (Subtype.ext h),?_⟩,?_⟩
  · intro s h
    obtain ⟨i,e'⟩ := q.surjective ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    exact ⟨i,congrArg Subtype.val e'⟩
  · intro i j h
    have le : probability d (f i) ≤ probability d (f j) :=
      Tuple.monotone_sort φ (show i ≤ j from Nat.le_of_lt (by omega : i.val < j.val))
    refine ⟨le,le_of_not_gt ?_⟩
    intro gt
    apply mem j
    refine ⟨fun s => if s=f i then 1 else 0, ⟨fun s => ite_nonneg zero_le_one le_rfl,by simp⟩,?_⟩
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact Or.inl ⟨le,gt⟩
abbrev Bounds (s : Offer p) :=
  (0 ≤ probability d s ∧ probability d s ≤ 1) ∧
  0 ≤ rev d s ∧ (∀ j : Fare p, j.val=0 → rev d s ≤ d.fare j*probability d s) ∧
  (s.card=0 → probability d s=0 ∧ rev d s=0 ∧ d.noPurchase s=1)
theorem bounds (hd : (gold p).accepts d) (s : Offer p) : Bounds d s := by
  obtain ⟨_,a,b,_,_,c,e⟩ := hd
  have g : 0 ≤ probability d s := Finset.sum_nonneg (fun j _ => (c s j).1)
  have t := e s
  refine ⟨⟨g,by linarith [t.1,t.2]⟩,Finset.sum_nonneg
    (fun j _ => mul_nonneg (a j) (c s j).1),?_,?_⟩
  · intro k hk
    unfold rev probability
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (b k j (show k.val ≤ j.val by omega)) (c s j).1
  · intro h
    have e' := t.2
    rw [Finset.card_eq_zero.mp h] at e' ⊢
    simpa [rev,probability] using e'
theorem empty (hd : (gold p).accepts d) (s : Offer p) (hs : s.card=0) : Keep d s := by
  obtain ⟨q,r,_⟩ := (bounds d hd s).2.2.2 hs
  let j : Fare p := ⟨0,hd.1⟩
  rintro ⟨a,⟨nn,_⟩,h⟩
  have nn' : 0 ≤ ∑ v,a v * probability d v := Finset.sum_nonneg fun v _ =>
      mul_nonneg (nn v) (bounds d hd v).1.1
  have le : (∑ v,a v * rev d v) ≤ d.fare j * ∑ v,a v * probability d v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((bounds d hd v).2.2.1 j rfl) (nn v)
  rcases h with ⟨e,g⟩|⟨e,g⟩
  · rw [le_antisymm (e.trans_eq q) nn',mul_zero] at le
    exact (not_lt_of_ge (le.trans_eq r.symm)) g
  · exact (not_lt_of_ge (q.trans_le nn')) e
theorem extent (hd : (gold p).accepts d) : 1 ≤ count d ∧ count d ≤ 2^p.products := by
  rw [←size]
  exact ⟨Finset.card_pos.mpr ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty d hd _ rfl⟩⟩,
    by simpa [Offer,Fare] using Finset.card_le_univ (offers d)⟩
def cost (s : Offer p) (b c : ℝ) := b+d.arrival*(rev d s-probability d s*(b-c))
theorem costEq (s : Offer p) (b c : ℝ) : cost d s b c = offerValue d b c s := by
  unfold cost offerValue;rw [revEq,add_comm]
theorem support (hd : (gold p).accepts d) (z : ℝ) :
    let M := sSup {v : ℝ| ∃ s : Offer p,(∃ j,j ∉ s) ∧ v=rev d s-z*probability d s}
    (∃ s : Offer p,(∃ j,j ∉ s) ∧ M=rev d s-z*probability d s) ∧
    ∀ s : Offer p,(∃ j,j ∉ s) → rev d s-z*probability d s ≤ M := by
  let A := Finset.univ.filter (fun s : Offer p => ∃ j,j ∉ s)
  let f := fun s => rev d s-z*probability d s
  have hn : A.Nonempty := ⟨∅,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨⟨0,hd.1⟩,Finset.not_mem_empty _⟩⟩⟩
  obtain ⟨s,h,e⟩ := Finset.exists_max_image A f hn
  have a := (Finset.mem_filter.mp h).2
  have g (u : Offer p) (hu : ∃ j,j ∉ u) := e u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  have eq : sSup {v : ℝ| ∃ s : Offer p,(∃ j,j ∉ s) ∧ v=rev d s-z*probability d s} = f s :=
    IsGreatest.csSup_eq ⟨⟨s,a,rfl⟩,fun v ⟨u,b,hv⟩ => hv.symm ▸ g u b⟩
  dsimp only
  rw [eq]
  exact ⟨⟨s,a,rfl⟩,g⟩
theorem identity (hd : (gold p).accepts d) (s : Offer p) (b c : ℝ) :
    (1-d.arrival+d.arrival*d.noPurchase s)*(0+b)+
      (∑ j in s,(d.arrival*d.chance s j)*(d.fare j+c)) = cost d s b c := by
  have e := (hd.2.2.2.2.2.2 s).2
  rw [show d.noPurchase s = 1-probability d s by linarith]
  have f (j) : d.arrival*d.chance s j*(d.fare j+c) =
      d.arrival*(d.fare j*d.chance s j+c*d.chance s j) := by ring
  simp only [cost,probability,rev,f,←Finset.mul_sum,Finset.sum_add_distrib]
  ring
theorem kernel (hd : (gold p).accepts d) (s : Offer p) :
    (1-d.arrival+d.arrival*d.noPurchase s)*1+(∑ j in s,d.arrival*d.chance s j*1)=1 := by
  have e := (hd.2.2.2.2.2.2 s).2
  rw [show d.noPurchase s = 1-probability d s by linarith]
  simp only [mul_one,← Finset.mul_sum,probability]
  ring

theorem edges (x : Raw p) (h : (gold p).feasible d x)
    (t : Fin (p.periods+1)) (k : Fin (p.seats+1)) (e : t.val=0 ∨ k.val=0) :
    x.revenue t k = 0 := by
  cases t using Fin.cases <;> cases k using Fin.cases
  · exact h.1
  · exact h.2.2.1 _
  · exact h.2.1 _
  · simp at e
theorem valueBound (hd : (gold p).accepts d) (x : Raw p) (h : (gold p).feasible d x)
    (t : Fin (p.periods+1)) (k : Fin (p.seats+1)) :
    0 ≤ x.revenue t k ∧ ∀ j : Fare p,j.val=0 →
      x.revenue t k ≤ d.fare j*(min t.val k.val:ℕ) := by
  have base (i : Fin (p.periods+1)) (l : Fin (p.seats+1)) (e : i.val=0 ∨ l.val=0) :
      0 ≤ x.revenue i l ∧ ∀ j : Fare p,j.val=0 →
        x.revenue i l ≤ d.fare j*(min i.val l.val:ℕ) :=
    ⟨(edges d x h i l e).ge,fun j _ => (edges d x h i l e).trans_le
      (mul_nonneg (hd.2.1 j) (Nat.cast_nonneg _))⟩
  induction t using Fin.induction generalizing k with
  | zero => exact base _ _ (Or.inl rfl)
  | succ t ih =>
    cases k using Fin.cases with
    | zero => exact base _ _ (Or.inr rfl)
    | succ k =>
      let s := x.chosen t k
      have eq : x.revenue t.succ k.succ =
          cost d s (x.revenue t.castSucc k.succ) (x.revenue t.castSucc k.castSucc) :=
        (h.2.2.2 t k).2.1.trans (costEq d _ _ _).symm
      have a := hd.2.2.2.1
      have b := hd.2.2.2.2.1
      obtain ⟨⟨g,z⟩,r,e,_⟩ := bounds d hd s
      have u : 0 ≤ 1-d.arrival*probability d s := sub_nonneg.2
        ((mul_le_of_le_one_right a z).trans b)
      have l := ih k.succ
      have y := ih k.castSucc
      rw [eq]
      unfold cost
      constructor
      · nlinarith only [mul_nonneg u l.1,mul_nonneg a r,mul_nonneg (mul_nonneg a g) y.1]
      · intro j hj
        have ne := hd.2.1 j
        let cap := d.fare j*(min t.succ.val k.succ.val:ℕ)
        have le : x.revenue t.castSucc k.succ ≤ cap :=
          (l.2 j hj).trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (min_le_min_right _ (Nat.le_succ _))) ne)
        have next : d.fare j+x.revenue t.castSucc k.castSucc ≤ cap := by
          apply le_trans (add_le_add_left (y.2 j hj) _)
          change d.fare j + d.fare j * (min t.val k.val:ℕ) ≤ d.fare j * (min (t.val+1) (k.val+1):ℕ)
          rw [show min (t.val+1) (k.val+1)=min t.val k.val + 1 by omega,Nat.cast_add,Nat.cast_one]
          exact le_of_eq (by ring)
        change _ ≤ cap
        nlinarith only [mul_le_mul_of_nonneg_left le u,
           mul_le_mul_of_nonneg_left next (mul_nonneg a g),mul_le_mul_of_nonneg_left (e j hj) a]
theorem fwd (hd : (gold p).accepts d) (x : Raw p) (h : (gold p).feasible d x) :
    ∃ y, (submitted p).feasible d y ∧ (submitted p).observe d y = x.chosen ∧
      (submitted p).value d y = x.revenue (Fin.last _) (Fin.last _) := by
  obtain ⟨f,r,w⟩ := listed d
  have eq (t : Fin p.periods) (k : Fin p.seats) : ∃ i, f i=x.chosen t k :=
    r.2.2 _ ((keepEq d _).mpr (h.2.2.2 t k).1)
  choose a ha using eq
  refine ⟨pack d f a x.revenue,?_,funext fun t => funext (ha t),rfl⟩
  refine ⟨fun s => eq_sub_of_add_eq (hd.2.2.2.2.2.2 s).2,bounds d hd,
    ⟨empty d hd,(extent d hd).1,(extent d hd).2,r⟩,w,fun z _ => support d hd z,
    fun t k => ⟨(a t k).isLt,r.1 _⟩,fun _ _ s => kernel d hd s,
    edges d x h,fun t k i => identity d hd (f i) _ _,?_,?_,valueBound d hd x h⟩
  · intro t k
    change _ = cost d (f (a t k)) _ _
    rw [ha,costEq]
    exact (h.2.2.2 t k).2.1
  · intro t k i
    change cost d (f i) _ _ ≤ cost d (f (a t k)) _ _
    rw [ha,costEq,costEq]
    exact ((h.2.2.2 t k).2.2 _ ((keepEq d _).mp (r.1 i))).trans_eq (h.2.2.2 t k).2.1
theorem bwd (f : IDX d → Offer p) (a : Pick d) (v : Table p)
    (h : (submitted p).feasible d (pack d f a v)) :
    (gold p).feasible d (Raw.mk (fun t k => f (a t k)) v) := by
  obtain ⟨_,_,⟨_,_,_,h1,h2,h3⟩,_,_,_,_,g,_,t,z,_⟩ := h
  have keep : ∀ i, Keep d (f i) := h1
  have all : ∀ s,Keep d s → ∃ i,f i=s := h3
  refine ⟨g _ _ (Or.inl rfl),fun i => g _ _ (Or.inr rfl),
    fun i => g _ _ (Or.inl rfl),?_⟩
  intro i j
  have eq : v i.succ j.succ = cost d (f (a i j)) (v i.castSucc j.succ) (v i.castSucc j.castSucc) :=
    t i j
  refine ⟨(keepEq d _).mp (keep _),eq.trans (costEq d _ _ _),?_⟩
  intro s hs
  obtain ⟨l,rfl⟩ := all s ((keepEq d _).mpr hs)
  rw [←costEq]
  exact le_trans (show cost d (f l) (v i.castSucc j.succ) (v i.castSucc j.castSucc) ≤
    cost d (f (a i j)) (v i.castSucc j.succ) (v i.castSucc j.castSucc) from z i j l) eq.ge
end Airline
open Airline
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=submitted p) rfl
  · exact fun d hd x h => fwd d hd x h
  · rintro d hd ⟨f,a,v⟩ h
    exact ⟨Raw.mk (fun i j => f (a i j)) v,bwd d f a v h,rfl,rfl⟩
end
#print axioms Airline.empty
#print axioms Airline.extent
#print axioms Airline.listed
#print axioms Airline.support
#print axioms Airline.identity
#print axioms Airline.valueBound
#print axioms Airline.fwd
#print axioms Airline.bwd
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Airline.empty
#check Airline.extent
#check Airline.listed
#check Airline.support
#check Airline.identity
#check Airline.valueBound
#check Airline.fwd
#check Airline.bwd
#check effective
