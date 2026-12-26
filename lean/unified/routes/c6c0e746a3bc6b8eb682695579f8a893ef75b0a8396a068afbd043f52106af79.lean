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
set_option maxHeartbeats 2600000
namespace Metro
abbrev W (p : Parameter) := Sc p → Line p → Nat → Nat → Line p → Nat → Nat
variable {p : Parameter} (d : Input p) (x : Plan p) (w : W p)
def B (l : Line p) (i : Visit l) (k : Train l) : ℝ := x.depart l k + (d.offset l i : ℝ)
def A (l : Line p) (i : Visit l) (k : Train l) := B d x l i k - d.dwell l i
def R (l : Line p) (i : Visit l) (k : Train l) (m : Line p) (j : Visit m) :=
   A d x l i k + (d.walk l i m j).elim 0 (fun f => (f : ℝ))
def D (l : Line p) (i : Visit l) (u : Tick p) := (u.val : ℝ)+1+d.offset l i
def evt (t : ℝ) := (∃ l i u, D d l i u=t) ∨
  (∃ l i,∃ k : Train l,k.val < x.count l ∧ (A d x l i k=t ∨ B d x l i k=t)) ∨
   ∃ l i,∃ k : Train l,∃ m j,d.walk l i m j ≠ none ∧ k.val < x.count l ∧ R d x l i k m j=t
abbrev atT (t : ℝ) (z : Nat) (a : ℝ) (n : Nat) := a<t ∨ a=t ∧ z≥n
def v (s : Sc p) (l : Line p) (i : Visit l) (k : Train l) (m : Line p) (j : Visit m) : ℝ :=
   w s l i.val k.val m j.val
def extA (s : Sc p) (m : Line p) (j : Visit m) (t : ℝ) (z : Nat) :=
  ∑ u, if atT t z (D d m j u) 1 then (d.arrival s m j u : ℝ) else 0
def incoming (s : Sc p) (m : Line p) (j : Visit m) (t : ℝ) (z : Nat) :=
  ∑ l, ∑ i, ∑ k : Train l,if d.walk l i m j ≠ none ∧ k.val < x.count l ∧ atT t z (R d x l i k m j) 2
    then v w s l i k m j else 0
def leaving (s : Sc p) (m : Line p) (j : Visit m) (t : ℝ) (z : Nat) :=
  ∑ k : Train m,if k.val < x.count m ∧ atT t z (B d x m j k) 3 then (x.board s m k j : ℝ) else 0
def Q (s : Sc p) (m : Line p) (j : Visit m) (t : ℝ) (z : Nat) :=
   extA d s m j t z + incoming d x w s m j t z - leaving d x s m j t z
def N (s : Sc p) (l : Line p) (k : Train l) (t : ℝ) (z : Nat) :=
   ∑ i : Visit l, ((if atT t z (B d x l i k) 3 then (x.board s l k i : ℝ) else 0) -
      (if atT t z (A d x l i k) 0 then (x.alight s l k i : ℝ) else 0))
def moving (s : Sc p) (t : ℝ) (z : Nat) :=
  ∑ l, ∑ i, ∑ k : Train l, ∑ m, ∑ j, if k.val < x.count l ∧ d.walk l i m j ≠ none ∧
    atT t z (A d x l i k) 0 ∧ ¬atT t z (R d x l i k m j) 2 then v w s l i k m j else 0
def out (s : Sc p) (t : ℝ) (z : Nat) :=
  ∑ l, ∑ i, ∑ k : Train l, if k.val < x.count l ∧ atT t z (A d x l i k) 0
    then (x.alight s l k i : ℝ) - ∑ m, ∑ j, v w s l i k m j else 0
def prev {n : Nat} (f : Fin n → Nat) (i : Fin n) :=
  ∑ j : Fin n, if j.val+1=i.val then (f j : ℝ) else 0
def prior (s : Sc p) (l : Line p) (k : Train l) (i : Visit l) := prev (x.load s l k) i
def isW := ∀ s l (i : Visit l) (k : Train l) m (j : Visit m),
  if d.walk l i m j ≠ none ∧ k.val < x.count l then
   v w s l i k m j ≤ d.fraction l i m j * x.alight s l k i ∧
   v w s l i k m j + 1 > d.fraction l i m j * x.alight s l k i
  else v w s l i k m j = 0
def rules (f : ℝ) :=
 (∀ l, (x.count l ≥ d.lowCount l ∧ x.count l ≤ d.highCount l) ∧ x.count l ≤ p.slots l) ∧
 (∀ l (k : Train l), if k.val<x.count l then x.depart l k ≥ 1 ∧ x.depart l k ≤ p.periods else x.depart l k = 0) ∧
 (∀ l (k : Train l), k.val<x.count l → (x.depart l k:ℝ) - prev (x.depart l) k ≥ max 1 (d.lowGap l:ℝ) ∧
         (x.depart l k:ℝ) - prev (x.depart l) k ≤ d.highGap l) ∧
 (∀ l, (∀ u : Tick p,(∑ k, if x.depart l k = u.val+1 then (1:ℝ) else 0) ≤ 1) ∧
       ∀ k : Train l, (∑ u : Tick p, if x.depart l k=u.val+1 then (1:ℝ) else 0) =
        if k.val<x.count l then (1:ℝ) else 0) ∧
 (∀ l i m j (b:ℝ),d.walk l i m j ≠ none →
    (∑ k : Train l, if k.val<x.count l ∧ R d x l i k m j - d.offset m j = b then (1:ℝ) else 0) ≤ 1) ∧
 (∀ s l (k : Train l) i, ¬ k.val<x.count l → ((x.board s l k i:ℝ)+x.alight s l k i+x.load s l k i=0 ∧
        ∀ m j,v w s l i k m j = 0)) ∧
 (∀ s l (k : Train l) i, k.val<x.count l →
    (x.alight s l k i:ℝ) ≥ d.alightFraction s l i * prior x s l k i ∧
    (x.alight s l k i:ℝ) < d.alightFraction s l i * prior x s l k i+1 ∧
    (x.alight s l k i:ℝ) ≤ prior x s l k i) ∧
 isW d x w ∧
 (∀ s l (k : Train l) i, k.val<x.count l →
    (x.load s l k i:ℝ) = prior x s l k i - x.alight s l k i + x.board s l k i ∧
    (x.load s l k i:ℝ) ≥ prior x s l k i - x.alight s l k i ∧ (x.load s l k i:ℝ) ≤ d.cap l) ∧
 (∀ s l k (i : Visit l), i.val+1=p.visits l → (x.board s l k i:ℝ)+x.load s l k i=0) ∧
 (evt d x f ∧ (∀ t, evt d x t → t ≤ f)) ∧
 (∀ s l i t (z:Fin 5),evt d x t → Q d x w s l i t z.val ≥ 0) ∧
 (∀ s l i (k : Train l), k.val<x.count l → (x.board s l k i:ℝ) ≤ Q d x w s l i (B d x l i k) 2) ∧
 (∀ s l k t (z:Fin 5),evt d x t → N d x s l k t z.val ≥ 0 ∧ N d x s l k t z.val ≤ d.cap l) ∧
 (∀ s t (z:Fin 5),evt d x t → moving d x w s t z.val ≥ 0 ∧ out d x w s t z.val ≥ 0 ∧
   (∑ l,∑ i,extA d s l i t z.val) = (out d x w s t z.val + (∑ l,∑ i,Q d x w s l i t z.val) +
      (∑ l,∑ k,N d x s l k t z.val) + moving d x w s t z.val)) ∧
 (∀ s t (z:Fin 5), t=f ∧ z.val=4 → moving d x w s t z.val + (∑ l,∑ k,N d x s l k t z.val) = 0) ∧
 ∀ s, (∑ l,∑ i,Q d x w s l i f 4) ≥
       ∑ l,∑ i,∑ u : Tick p, if u.val+1=p.periods then Q d x w s l i (D d l i u) 4 else 0
theorem bind (f : ℝ) : (submitted p).feasible d (x,w,f) ↔ rules d x w f := by
  exact Iff.rfl
theorem fin {α : Type} [Finite α] (g : α → ℝ → Prop)
  (h : ∀ a, Set.Finite {t | g a t}) : Set.Finite {t | ∃ a, g a t} := by
  simpa [Set.setOf_exists] using Set.finite_iUnion h
theorem both (g h : ℝ → Prop) (x : Set.Finite {t | g t}) (y : Set.Finite {t | h t}) :
  Set.Finite {t | g t ∨ h t} := x.union y
theorem right (e : Prop) (g : ℝ → Prop) (h : Set.Finite {t | g t}) :
  Set.Finite {t | e ∧ g t} := h.subset fun _ hx => hx.2
theorem one (b : ℝ) : Set.Finite {t | b=t} := by simp [eq_comm]
theorem maxTime (hd : valid d) (hl : 0<p.lines) : ∃ f, evt d x f ∧ ∀ a,evt d x a → a≤f := by
  have h : Set.Finite {t | evt d x t} := by
    unfold evt
    apply both
    · apply fin; intro l; apply fin; intro i; apply fin; intro u; exact one _
    apply both
    · apply fin; intro l; apply fin; intro i; apply fin; intro k
      apply Metro.right; exact both _ _ (one _) (one _)
    apply fin; intro l; apply fin; intro i; apply fin; intro k
    apply fin; intro m; apply fin; intro j; apply Metro.right; apply Metro.right; exact one _
  have he : h.toFinset.Nonempty := by
    let l : Line p := ⟨0,hl⟩
    let j : Visit l := ⟨0,(hd.2.2.2.2.1 l).1⟩
    refine ⟨D d l j ⟨0,hd.1⟩,h.mem_toFinset.mpr ?_⟩
    exact Or.inl ⟨l,j,⟨0,hd.1⟩,rfl⟩
  obtain ⟨a,ha,b⟩ := Finset.exists_max_image _ id he
  exact ⟨a,h.mem_toFinset.mp ha,fun t ht => b t (h.mem_toFinset.mpr ht)⟩
theorem prevZero {n} (g : Fin n → Nat) {i : Fin n} (e : i.val=0) : prev g i=0 := by simp [prev,e]
theorem prevEq {n} (g : Fin n → Nat) {i j : Fin n} (e : j.val+1=i.val) : prev g i=(g j:ℝ) := by
  unfold prev
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact if_pos e
  · intro b _ ne; exact if_neg fun h => ne (Fin.ext (by omega))
theorem next {n} {i : Fin n} (e : i.val≠0) : ∃ j : Fin n,j.val+1=i.val :=
  ⟨⟨i.val-1,by omega⟩,by simp;omega⟩
theorem unique {n} (P : Fin n → Prop) [DecidablePred P] (h : ∀ a b,P a → P b → a=b) :
    (∑ k, if P k then (1:ℝ) else 0) ≤ 1 := by
  by_cases e : ∃ a,P a
  · obtain ⟨a,ha⟩ := e
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [ha]
    · exact fun b _ ne => if_neg (fun hb => ne (h b a hb ha))
  · simp [show ∀ a,¬ P a from not_exists.mp e]

def active (ht : timetable d x) (l : Line p) {k : Train l} (h : k.val < x.count l) :=
  Eq.mp (if_pos h) (ht.2 l k)
theorem incr (hd : valid d) (ht : timetable d x) (l : Line p)
    (a b : Train l) (h : b.val<x.count l) (e : a.val < b.val) :
    x.depart l a < x.depart l b := by
  have j : 0<d.lowGap l := (hd.2.2.2.2.1 l).2.2.2.1
  obtain ⟨c,ec⟩ := next (i:=b) (by omega)
  have g := ((active d x ht l h).2.2.2 c ec).1
  by_cases eq : a=c
  · subst c;omega
  · have n : a.val<c.val := by have : a.val≠c.val := fun t => eq (Fin.ext t);omega
    have u := incr hd ht l a c (by omega) n
    omega
termination_by b.val
decreasing_by exact Nat.lt_of_succ_le ec.le
theorem inj (hd : valid d) (ht : timetable d x) (l : Line p)
    (a b : Train l) (ha : a.val<x.count l) (hb : b.val<x.count l) (e : x.depart l a=x.depart l b) : a=b := by
  rcases lt_trichotomy a.val b.val with h|h|h
  · exact False.elim ((incr d x hd ht l a b hb h).ne e)
  · exact Fin.ext h
  · exact False.elim ((incr d x hd ht l b a ha h).ne e.symm)
theorem ceil (a : ℝ) (b : Nat) (h : 0≤a) :
    b=⌈a⌉₊ ↔ a ≤ (b:ℝ) ∧ (b:ℝ)<a+1 := by
  constructor
  · rintro rfl;exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one h⟩
  · rintro ⟨l,r⟩
    have ll := Nat.ceil_le.mpr l
    have rr := Nat.le_ceil a
    have u : b < ⌈a⌉₊+1 := by exact_mod_cast (show (b:ℝ) < (⌈a⌉₊:ℝ) + 1 by linarith)
    omega
def assign (s : Sc p) (l : Line p) (i k : Nat) (m : Line p) (j : Nat) :=
  if a : i < p.visits l then if b : k < p.slots l then if c : j < p.visits m then
    if d.walk l ⟨i,a⟩ m ⟨j,c⟩ ≠ none ∧ k < x.count l then transferQty d x s l ⟨i,a⟩ m ⟨j,c⟩ ⟨k,b⟩ else 0
    else 0 else 0 else 0
theorem floor (hd : valid d) : isW d x w ↔ ∀ s l (i : Visit l) (k : Train l) m (j : Visit m),
    v w s l i k m j =
     if d.walk l i m j ≠ none ∧ k.val < x.count l then (transferQty d x s l i m j k:ℝ) else 0 := by
  unfold isW
  apply forall_congr';intro s;apply forall_congr';intro l;apply forall_congr';intro i
  apply forall_congr';intro k;apply forall_congr';intro m;apply forall_congr';intro j
  split
  · unfold transferQty v
    have r := hd.2.2.2.2.2.2.1
    rw [Nat.cast_inj,eq_comm,Nat.floor_eq_iff (mul_nonneg (r l i m j).1 (Nat.cast_nonneg _))]
  · rfl
theorem assigned (hd : valid d) : isW d x (assign d x) := by
  rw [floor d x _ hd]
  intro s l i k m j
  simp only [v,assign,dif_pos i.isLt,dif_pos k.isLt,dif_pos j.isLt,Fin.eta]
  split <;> simp
theorem qeq (hd : valid d) (hw : isW d x w) (s : Sc p) (m : Line p) (j : Visit m)
    (t : Int) (b : Bool) :
    Q d x w s m j t (if b then 4 else 2) = (queue d x s m j t b : ℝ) := by
  unfold queue Q extA incoming leaving
  rw [Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_sum,Int.cast_sum]
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl;intro u _
      cases b <;> simp [atT,D,← le_iff_lt_or_eq] <;> norm_cast
    · apply Finset.sum_congr rfl;intro l _;rw [Int.cast_sum]
      apply Finset.sum_congr rfl;intro i _;rw [Int.cast_sum]
      apply Finset.sum_congr rfl;intro k _
      rw [(floor d x w hd).mp hw]
      cases hc : d.walk l i m j with
      | none => simp
      | some a =>
        have e : R d x l i k m j = ((boardAt d x l k i - d.dwell l i + a : Int):ℝ) := by
          simp [R,A,B,hc,Option.elim,boardAt]
        rw [e]
        by_cases h : k.val<x.count l <;> cases b <;> simp [atT,h,← le_iff_lt_or_eq] <;> norm_cast
  · apply Finset.sum_congr rfl;intro k _
    have e : B d x m j k = (boardAt d x m k j:ℝ) := by simp [B,boardAt]
    rw [e];cases b <;> simp [atT]
theorem atLe {t a : ℝ} {z n : Nat} (h : atT t z a n) : a≤t := by rcases h with h|h;exact h.le; exact h.1.le
theorem link {a b c : ℝ} {z n : Nat} (hn : n≤3) (e : a≤b) (h : atT c z b 3) : atT c z a n := by
  rcases lt_or_eq_of_le e with g|g
  · exact Or.inl (g.trans_le (atLe h))
  · subst b;exact h.imp_right (fun r => ⟨r.1,hn.trans r.2⟩)
theorem compare (a t : ℝ) (z n : Nat) (h : n≤z) : atT t z a n ↔ a≤t := by
  simp [atT,h,← le_iff_lt_or_eq]
theorem nonneg (s : Sc p) (l : Line p) (i : Visit l)
    (h : ∀ k : Train l,k.val<x.count l → 0≤Q d x w s l i (B d x l i k) 4) (t : ℝ) (z : Nat) :
    0≤Q d x w s l i t z := by
  let ks := Finset.univ.filter fun k : Train l => k.val<x.count l ∧ atT t z (B d x l i k) 3
  unfold Q extA incoming leaving
  by_cases hs : ks.Nonempty
  · obtain ⟨k,hk,m⟩ := Finset.exists_max_image _ (B d x l i) hs
    obtain ⟨k1,k2⟩ := (Finset.mem_filter.mp hk).2
    refine (h k k1).trans (sub_le_sub (add_le_add ?_ ?_) ?_)
    · apply Finset.sum_le_sum; intro u _
      split
      · rename_i he;rw [if_pos (link (by decide) (atLe he) k2)]
      · split; apply Nat.cast_nonneg;exact le_rfl
    · apply Finset.sum_le_sum;intro a _;apply Finset.sum_le_sum;intro b _;apply Finset.sum_le_sum;intro c _
      split
      · rename_i he;rw [if_pos (And.intro he.1 (And.intro he.2.1 (link (by decide) (atLe he.2.2) k2)))]
      · split; apply Nat.cast_nonneg;exact le_rfl
    · apply Finset.sum_le_sum;intro a _
      split
      · rename_i he
        rw [if_pos (And.intro he.1 ((compare _ _ 4 3 (by decide)).mpr (m a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))))]
      · split; apply Nat.cast_nonneg;exact le_rfl
  · have hz (k : Train l) : ¬(k.val<x.count l ∧ atT t z (B d x l i k) 3) :=
      fun e => hs ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    simp only [if_neg (hz _),Finset.sum_const_zero,sub_zero]
    refine add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_)
    · intro u _;split;apply Nat.cast_nonneg;exact le_rfl
    · intro a _;apply Finset.sum_nonneg;intro b _;apply Finset.sum_nonneg;intro c _
      split;apply Nat.cast_nonneg;exact le_rfl

def off := ∀ s l (k : Train l) i,¬k.val<x.count l → x.board s l k i=0 ∧ x.alight s l k i=0 ∧ x.load s l k i=0
def lastT (f : ℝ) := ∀ t,evt d x t → t≤f
theorem paid {f : ℝ} (hf : lastT d x f) (ho : off x) (s : Sc p) (l : Line p) (i : Visit l) :
   leaving d x s l i f 4 = ∑ k,(x.board s l k i:ℝ) := by
  apply Finset.sum_congr rfl;intro k _
  by_cases h : k.val<x.count l
  · exact if_pos ⟨h,(compare _ _ _ _ (by decide)).mpr (hf _ (Or.inr (Or.inl ⟨l,i,k,h,Or.inr rfl⟩)))⟩
  · simp [h,(ho s l k i h).1]
theorem finalQ (hd : valid d) (hw : isW d x w) {f : ℝ} (hf : lastT d x f) (ho : off x)
    (s : Sc p) (l : Line p) (i : Visit l) :
    Q d x w s l i f 4 = (finalQueue d x s l i:ℝ) := by
  unfold finalQueue Q extA incoming
  rw [paid d x hf ho,Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_sum,Int.cast_sum]
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl;intro u _
      rw [if_pos ((compare _ _ 4 1 (by decide)).mpr (hf _ (Or.inl ⟨l,i,u,rfl⟩))),Int.cast_natCast]
    · apply Finset.sum_congr rfl;intro a _;rw [Int.cast_sum]
      apply Finset.sum_congr rfl;intro b _;rw [Int.cast_sum]
      apply Finset.sum_congr rfl;intro k _
      rw [(floor d x w hd).mp hw]
      by_cases e : d.walk a b l i ≠ none ∧ k.val<x.count a
      · have m := hf _ (Or.inr (Or.inr ⟨a,b,k,l,i,e.1,e.2,rfl⟩))
        have n := (compare _ _ 4 2 (by decide)).mpr m
        have z : (d.walk a b l i).isSome := by cases ec : d.walk a b l i <;> simp;exact e.1 ec
        simp [e.1,e.2,n,z]
      · by_cases g : k.val<x.count a
        · have r : d.walk a b l i = none := Classical.byContradiction fun q => e ⟨q,g⟩
          simp [r]
        · simp [g]
  · simp
theorem late (hd : valid d) (ht : timetable d x) {f : ℝ} (hf : lastT d x f) (ho : off x)
    (s : Sc p) (l : Line p) (i : Visit l) :
   (∑ u : Tick p,if u.val+1=p.periods then Q d x w s l i (D d l i u) 4 else 0) ≤ Q d x w s l i f 4 := by
  let u : Tick p := ⟨p.periods-1,by have := hd.1;omega⟩
  have eu : u.val+1=p.periods := Nat.sub_add_cancel hd.1
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _),if_pos eu]
  · unfold Q extA incoming
    rw [paid d x hf ho]
    apply sub_le_sub (add_le_add ?_ ?_)
    · apply Finset.sum_le_sum;intro k _
      by_cases e : k.val<x.count l
      · have a := (active d x ht l e).2.1
        have b : B d x l i k ≤ D d l i u := by
          unfold B D;apply add_le_add_right; exact_mod_cast (show x.depart l k ≤ u.val+1 by omega)
        rw [if_pos (And.intro e ((compare _ _ 4 3 (by decide)).mpr b))]
      · simp [e,(ho s l k i e).1]
    · apply Finset.sum_le_sum;intro a _
      rw [if_pos ((compare _ _ 4 1 (by decide)).mpr (hf _ (Or.inl ⟨l,i,a,rfl⟩)))]
      split; exact le_rfl;exact Nat.cast_nonneg _
    · apply Finset.sum_le_sum;intro a _;apply Finset.sum_le_sum;intro b _;apply Finset.sum_le_sum;intro k _
      split
      · rename_i e
        have m := hf _ (Or.inr (Or.inr ⟨a,b,k,l,i,e.1,e.2.1,rfl⟩))
        rw [if_pos (And.intro e.1 (And.intro e.2.1 ((compare _ _ 4 2 (by decide)).mpr m)))]
      · split; apply Nat.cast_nonneg;exact le_rfl
  · intro b _ ne; exact if_neg fun g => ne (Fin.ext (by omega))
theorem bill (hd : valid d) (hw : isW d x w) {f : ℝ} (hf : lastT d x f) (ho : off x) :
    (submitted p).value d (x,w,f) = (gold p).value d x := by
  have he (s : Sc p) (l : Line p) (i : Visit l) (u : Tick p) :
     Q d x w s l i (D d l i u) 4 = (queue d x s l i (u.val+1+d.offset l i : Nat) true:ℝ) := by
    have a := qeq d x w hd hw s l i (u.val+1+d.offset l i : Nat) true
    simpa [D] using a
  dsimp only [gold,WholeReference.model,waiting]
  simp only [← he,← finalQ d x w hd hw hf ho]
  rfl
def orderOK := ∀ l (a b : Visit l),a.val+1=b.val → d.offset l a + d.dwell l b < d.offset l b
theorem earlier (ord : orderOK d) (l : Line p) (k : Train l) (a b : Visit l) (e : a.val<b.val) :
    B d x l a k < A d x l b k := by
  obtain ⟨c,ec⟩ := next (i:=b) (by omega)
  have g : B d x l c k < A d x l b k := by
    have t : (d.offset l c:ℝ) + d.dwell l b < d.offset l b := by exact_mod_cast ord l c b ec
    unfold A B;linarith
  by_cases eq : a=c
  · subst c;assumption
  · have n : a.val<c.val := by have : a.val≠c.val := fun t => eq (Fin.ext t);omega
    have u := earlier ord l k a c n
    exact u.trans_le ((sub_le_self _ (Nat.cast_nonneg _)).trans g.le)
termination_by b.val
decreasing_by exact Nat.lt_of_succ_le ec.le
theorem telesc {n} (u : Fin n → Nat) (g : Fin n → ℝ)
    (hg : ∀ i,g i = (u i:ℝ) - prev u i) (a : Fin n) :
    (∑ i : Fin n, if i.val<a.val then g i else 0)=prev u a := by
  by_cases z : a.val=0
  · simp [z,prev]
  obtain ⟨c,ec⟩ := next z
  have step (i : Fin n) : (if i.val<a.val then g i else 0) =
        (if i.val<c.val then g i else 0) + (if i=c then g c else 0) := by
    by_cases h : i=c
    · subst i; simp [show c.val < a.val by omega]
    · have e : i.val ≠ c.val := fun e => h (Fin.ext e)
      simp [h,show i.val<a.val ↔ i.val<c.val by omega]
  simp_rw [step]
  rw [Finset.sum_add_distrib,telesc u g hg c,prevEq u ec]
  simp [hg]
termination_by a.val
decreasing_by exact Nat.lt_of_succ_le ec.le
theorem onTrain (ord : orderOK d) (hp : passengerFlow d x) (s : Sc p) (l : Line p)
   (k : Train l) (t : ℝ) (z : Nat) :
   (0 ≤ N d x s l k t z ∧ N d x s l k t z ≤ d.cap l) ∧ (lastT d x t → z=4 → N d x s l k t z=0) := by
  have ab (i : Visit l) : A d x l i k ≤ B d x l i k := sub_le_self _ (Nat.cast_nonneg _)
  by_cases e : k.val<x.count l
  · have hh := fun i => Eq.mp (if_pos e) (hp.1 s l k i)
    have law (i : Visit l) : (x.board s l k i:ℝ) - x.alight s l k i = x.load s l k i - prior x s l k i := by
      have a := (hh i).2.2.1
      have b : (x.load s l k i : ℝ) + x.alight s l k i = prior x s l k i + x.board s l k i := by
        unfold prior prev
        simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using congrArg (Nat.cast : Nat → ℝ) a
      linarith
    let seen := Finset.univ.filter fun i : Visit l => atT t z (A d x l i k) 0
    by_cases h : seen.Nonempty
    · obtain ⟨a,ha,m⟩ := Finset.exists_max_image _ Fin.val h
      have aa := (Finset.mem_filter.mp ha).2
      have eq : N d x s l k t z = prior x s l k a + ((if atT t z (B d x l a k) 3 then
         (x.board s l k a:ℝ) else 0) - x.alight s l k a) := by
        unfold N prior
        have expand (y : ℝ) : y = ∑ i : Visit l, if i=a then y else 0 := by simp
        rw [← telesc (x.load s l k) (fun i => (x.board s l k i:ℝ)-x.alight s l k i) law a,
            expand ((if atT t z (B d x l a k) 3 then
              (x.board s l k a:ℝ) else 0)-x.alight s l k a)]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro i _
        rcases lt_trichotomy i.val a.val with lt|eq|gt
        · have bd : atT t z (B d x l i k) 3 := Or.inl ((earlier d x ord l k i a lt).trans_le (atLe aa))
          have ne : i≠a := fun r => lt.ne (congrArg Fin.val r)
          simp [lt,bd,link (n:=0) (by decide) (ab i) bd,ne]
        · have hia := Fin.ext eq;subst i;simp [aa]
        · have no : ¬atT t z (A d x l i k) 0 := fun q => gt.not_le (m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))
          have nb : ¬atT t z (B d x l i k) 3 := fun q => no (link (by decide) (ab i) q)
          have ne : i≠a := fun r => gt.ne (congrArg Fin.val r.symm)
          simp [no,nb,ne,gt.not_lt]
      have cap : (x.load s l k a:ℝ) ≤ d.cap l := by exact_mod_cast (hh a).2.2.2.1
      have al : (x.alight s l k a:ℝ) ≤ prior x s l k a := by
        unfold prior prev
        simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using (Nat.cast_le (α:=ℝ)).mpr (hh a).2.1
      rw [eq]
      constructor
      · split <;> constructor <;> linarith [law a,Nat.cast_nonneg (α:=ℝ) (x.board s l k a)]
      · rintro hf rfl
        have b : atT t 4 (B d x l a k) 3 :=
          (compare _ _ _ _ (by decide)).mpr (hf _ (Or.inr (Or.inl ⟨l,a,k,e,Or.inr rfl⟩)))
        have endp : a.val+1=p.visits l := by
          by_contra hne
          let i : Visit l := ⟨a.val+1,by omega⟩
          have u : atT t 4 (A d x l i k) 0 :=
            (compare _ _ _ _ (by decide)).mpr (hf _ (Or.inr (Or.inl ⟨l,i,k,e,Or.inl rfl⟩)))
          exact Nat.not_succ_le_self a.val (m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩))
        have z0 := (hh a).2.2.2.2.1 endp
        have l0 := law a;rw [z0,Nat.cast_zero] at l0;rw [if_pos b];linarith
    · have ez : N d x s l k t z=0 := by
        apply Finset.sum_eq_zero;intro i _
        have no : ¬atT t z (A d x l i k) 0 := fun q => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩
        have nb : ¬atT t z (B d x l i k) 3 := fun q => no (link (by decide) (ab i) q)
        simp [nb,no]
      simp [ez]
  · have ez : N d x s l k t z=0 := by
      apply Finset.sum_eq_zero;intro i _
      have r := Eq.mp (if_neg e) (hp.1 s l k i)
      simp [r.1,r.2.1]
    simp [ez]
theorem swap {α β : Type} [Fintype α] [Fintype β] {γ : α → Type} [∀ a,Fintype (γ a)]
    (g : ∀ a,γ a → β → ℝ) :
    (∑ b, ∑ a, ∑ c,g a c b) = ∑ a,∑ c,∑ b,g a c b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _;rw [Finset.sum_comm]
theorem cross {α β : Type} [Fintype α] {γ δ : α → Type} [∀ a,Fintype (γ a)] [∀ a,Fintype (δ a)]
    [Fintype β] {ε : β → Type} [∀ b,Fintype (ε b)]
    (g : ∀ a,γ a → δ a → ∀ b, ε b → ℝ) :
    (∑ b, ∑ e, ∑ a,∑ c,∑ v,g a c v b e) = ∑ a,∑ c,∑ v,∑ b,∑ e,g a c v b e := by
  have step {ι : Type} [Fintype ι] (f : ∀ a,γ a → δ a → ι → ℝ) :
    (∑ b,∑ a,∑ c,∑ v,f a c v b) = ∑ a,∑ c,∑ v,∑ b,f a c v b := by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro a _;exact swap (fun c v b => f a c v b)
  rw [← step (fun a c v b => ∑ e,g a c v b e)]
  apply Finset.sum_congr rfl;intro b _
  exact step (fun a c v e => g a c v b e)
theorem mv (s : Sc p) (t : ℝ) (z : Nat) : 0≤moving d x w s t z ∧
    (lastT d x t → z=4 → moving d x w s t z=0) := by
  constructor
  · unfold moving
    iterate 5 (apply Finset.sum_nonneg; intro a _)
    split;apply Nat.cast_nonneg;exact le_rfl
  · rintro h rfl
    unfold moving
    apply Finset.sum_eq_zero;intro l _;apply Finset.sum_eq_zero;intro i _
    apply Finset.sum_eq_zero;intro k _;apply Finset.sum_eq_zero;intro m _;apply Finset.sum_eq_zero;intro j _
    exact if_neg fun e => e.2.2.2 ((compare _ _ 4 2 (by decide)).mpr
      (h _ (Or.inr (Or.inr ⟨l,i,k,m,j,e.2.1,e.1,rfl⟩))))
theorem nnout (hd : valid d) (hw : isW d x w) (s : Sc p) (t : ℝ) (z : Nat) : 0≤out d x w s t z := by
  unfold out
  apply Finset.sum_nonneg;intro l _;apply Finset.sum_nonneg;intro i _;apply Finset.sum_nonneg;intro k _
  split
  · apply sub_nonneg.mpr
    have f := hd.2.2.2.2.2.2
    have h := mul_le_mul_of_nonneg_right (f.2 l i) (Nat.cast_nonneg (α:=ℝ) (x.alight s l k i))
    rw [one_mul,Finset.sum_mul] at h
    apply le_trans _ h
    apply Finset.sum_le_sum;intro m _;rw [Finset.sum_mul]
    apply Finset.sum_le_sum;intro j _
    have e := hw s l i k m j
    split at e
    · exact e.1
    · rw [e];exact mul_nonneg (f.1 l i m j).1 (Nat.cast_nonneg _)
  · exact le_rfl
theorem balance (hw : isW d x w) (ho : off x) (s : Sc p) (t : ℝ) (z : Nat) :
   (∑ l,∑ i,extA d s l i t z) = out d x w s t z + (∑ l,∑ i,Q d x w s l i t z) +
      (∑ l,∑ k,N d x s l k t z) + moving d x w s t z := by
  have con : (∑ m,∑ j,incoming d x w s m j t z) + moving d x w s t z + out d x w s t z +
         (∑ l,∑ k,N d x s l k t z) = (∑ l,∑ i,leaving d x s l i t z) := by
    unfold incoming moving out N leaving
    rw [cross]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro l _
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun k i =>
       (if atT t z (B d x l i k) 3 then (x.board s l k i:ℝ) else 0) -
       (if atT t z (A d x l i k) 0 then (x.alight s l k i:ℝ) else 0))]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro k _
    have m : (∑ a,∑ b,if d.walk l i a b ≠ none ∧ k.val < x.count l ∧ atT t z (R d x l i k a b) 2
        then v w s l i k a b else 0) +
        (∑ a,∑ b,if k.val < x.count l ∧ d.walk l i a b ≠ none ∧ atT t z (A d x l i k) 0 ∧
           ¬atT t z (R d x l i k a b) 2 then v w s l i k a b else 0) =
        if k.val < x.count l ∧ atT t z (A d x l i k) 0 then (∑ a,∑ b,v w s l i k a b) else 0 := by
      rw [← Finset.sum_add_distrib]
      by_cases ha : k.val < x.count l ∧ atT t z (A d x l i k) 0
      · rw [if_pos ha]
        apply Finset.sum_congr rfl;intro a _;rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl;intro b _
        by_cases hc : d.walk l i a b ≠ none
        · by_cases u : atT t z (R d x l i k a b) 2 <;> simp [ha.1,ha.2,hc,u]
        · have e := hw s l i k a b;simp [hc] at e;simp [hc,e]
      · rw [if_neg ha]
        apply Finset.sum_eq_zero;intro a _;rw [← Finset.sum_add_distrib];apply Finset.sum_eq_zero;intro b _
        have le : A d x l i k ≤ R d x l i k a b := by
          unfold R
          cases d.walk l i a b <;> simp [Option.elim]
        have no : ¬(d.walk l i a b ≠ none ∧ k.val<x.count l ∧ atT t z (R d x l i k a b) 2) :=
          fun e => ha ⟨e.2.1,(compare _ _ z 0 (Nat.zero_le _)).mpr (le.trans (atLe e.2.2))⟩
        rw [if_neg no,if_neg (fun e => ha ⟨e.1,e.2.2.1⟩),add_zero]
    rw [m]
    by_cases hk : k.val<x.count l
    · by_cases he : atT t z (A d x l i k) 0 <;> simp [hk,he] <;> ring
    · have r := ho s l k i hk;simp [hk,r.1,r.2.1]
  unfold Q
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [← con];ring
theorem pad (h : passengerFlow d x) : off x :=
  fun s l k i e => Eq.mp (if_neg e) (h.1 s l k i)
theorem priorCast (s : Sc p) (l : Line p) (k : Train l) (i : Visit l) :
   prior x s l k i = ((∑ j : Visit l, if j.val+1=i.val then x.load s l k j else 0 : Nat):ℝ) := by
  simp [prior,prev]
theorem qboard (hd : valid d) (hw : isW d x w) (s : Sc p) (l : Line p) (k : Train l) (i : Visit l) :
    (x.board s l k i:ℝ) ≤ Q d x w s l i (B d x l i k) 2 ↔
    (x.board s l k i:Int) ≤ queue d x s l i (boardAt d x l k i) false := by
  rw [show B d x l i k=(boardAt d x l k i:ℝ) by simp [B,boardAt]]
  rw [show Q d x w s l i (boardAt d x l k i) 2 = (queue d x s l i (boardAt d x l k i) false:ℝ)
          from qeq d x w hd hw s l i (boardAt d x l k i) false]
  norm_cast
theorem qlater (hd : valid d) (hw : isW d x w) (s : Sc p) (l : Line p) (i : Visit l) (t : Int) :
    0≤Q d x w s l i t 4 ↔ 0≤queue d x s l i t true := by
  rw [show Q d x w s l i t 4=(queue d x s l i t true:ℝ) from qeq d x w hd hw s l i t true]
  norm_cast
theorem back (hd : valid d) (f : ℝ) (h : rules d x w f) : timetable d x ∧ passengerFlow d x := by
  obtain ⟨c,a,g,_,_,u,r,hw,l,last,_,n,b,_⟩ := h
  constructor
  · refine ⟨fun i => (c i).1,?_⟩
    intro i k;split
    · rename_i e
      have t := Eq.mp (if_pos e) (a i k)
      have j := g i k e
      have h1 := (max_le_iff.mp j.1).2
      have h2 := j.2
      refine ⟨t.1,t.2,?_,?_⟩
      · intro z
        rw [prevZero _ z,sub_zero] at h1 h2
        exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
      · intro q eq
        rw [prevEq _ eq] at h1 h2
        have l1 : (x.depart i q:ℝ)+d.lowGap i ≤ x.depart i k := by linarith
        have l2 : (x.depart i k:ℝ) ≤ x.depart i q+(d.highGap i:ℝ) := by linarith
        exact ⟨by exact_mod_cast l1,by exact_mod_cast l2⟩
    · rename_i e;exact Eq.mp (if_neg e) (a i k)
  constructor
  · intro s i k j;split
    · rename_i e
      obtain ⟨ra,rb,rc⟩ := r s i k j e
      obtain ⟨la,_,lc⟩ := l s i k j e
      rw [priorCast] at ra rb rc la
      dsimp only
      have z := hd.2.2.2.2.2.1 s i j
      refine ⟨(ceil _ _ (mul_nonneg z.1 (Nat.cast_nonneg _))).mpr ⟨ra,rb⟩,by exact_mod_cast rc,
        ?_,by exact_mod_cast lc,?_,(qboard d x w hd hw s i k j).mp (b s i j k e)⟩
      · rw [sub_add_eq_add_sub,eq_sub_iff_add_eq] at la
        exact_mod_cast la
      · intro jh
        have t := last s i k j jh
        have t0 : x.board s i k j+x.load s i k j=0 := by exact_mod_cast t
        omega
    · rename_i e
      have t : x.board s i k j+x.alight s i k j+x.load s i k j=0 := by exact_mod_cast (u s i k j e).1
      omega
  · intro s i j t
    apply (qlater d x w hd hw s i j t).mp
    apply nonneg
    intro k e
    exact n s i j _ 4 (Or.inr (Or.inl ⟨i,j,k,e,Or.inr rfl⟩))
theorem forward (hd : valid d) (ord : orderOK d) (ht : timetable d x) (hp : passengerFlow d x)
  (hw : isW d x w) (f : ℝ) (ef : evt d x f) (hf : lastT d x f) : rules d x w f := by
  have ho := pad d x hp
  have inactive (l : Line p) (k : Train l) (e : ¬k.val<x.count l) : x.depart l k=0 :=
    Eq.mp (if_neg e) (ht.2 l k)
  have used (l : Line p) (a : Train l) (u : Tick p) (e : x.depart l a=u.val+1) : a.val<x.count l := by
    by_contra h;have := inactive l a h;omega
  have hh := fun s l (k : Train l) i (e : k.val<x.count l) => Eq.mp (if_pos e) (hp.1 s l k i)
  refine ⟨fun l => ⟨ht.1 l,(ht.1 l).2.trans (hd.2.2.2.2.1 l).2.2.1⟩,
    ?_,?_,?_,?_,?_,?_,hw,?_,?_,⟨ef,hf⟩,?_,?_,fun s l k t z _ => (onTrain d x ord hp s l k t z.val).1,
    fun s t z _ => ⟨(mv d x w s t z.val).1,nnout d x w hd hw s t z.val,balance d x w hw ho s t z.val⟩,?_,
    fun s => Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun i _ => late d x w hd ht hf ho s l i))⟩
  · intro l k;split
    · rename_i e;exact ⟨(active d x ht l e).1,(active d x ht l e).2.1⟩
    · exact inactive l k (by assumption)
  · intro l k e
    have t := active d x ht l e
    have a := (hd.2.2.2.2.1 l).2.2.2.1
    rw [max_eq_right (by exact_mod_cast (show 1≤d.lowGap l from a))]
    by_cases z : k.val=0
    · rw [prevZero _ z,sub_zero]
      exact ⟨by exact_mod_cast (t.2.2.1 z).1,by exact_mod_cast (t.2.2.1 z).2⟩
    · obtain ⟨b,eb⟩ := next z
      rw [prevEq _ eb,ge_iff_le,le_sub_iff_add_le,sub_le_iff_le_add,add_comm (d.lowGap l:ℝ),add_comm (d.highGap l:ℝ)]
      exact_mod_cast t.2.2.2 b eb
  · intro l;constructor
    · intro u
      apply unique;intro a b ha hb;exact inj d x hd ht l a b (used l a u ha) (used l b u hb) (ha.trans hb.symm)
    · intro k;split
      · rename_i e
        have h := active d x ht l e
        let a : Tick p := ⟨x.depart l k-1,by omega⟩
        have eq : x.depart l k=a.val+1 := (Nat.sub_add_cancel h.1).symm
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),if_pos eq]
        intro b _ ne;exact if_neg fun r => ne (Fin.ext (by omega))
      · rename_i e;simp [inactive l k e]
  · intro l i m j t _
    apply unique;intro a b ha hb
    apply inj d x hd ht l a b ha.1 hb.1
    have eq := ha.2.trans hb.2.symm
    unfold R A B at eq
    exact_mod_cast (show (x.depart l a:ℝ)=x.depart l b by linarith)
  · intro s l k i e
    obtain ⟨a,b,c⟩ := ho s l k i e
    refine ⟨by simp [a,b,c],fun m j => ?_⟩
    simpa [e] using hw s l i k m j
  · intro s l k i e
    have r := hh s l k i e
    have z := hd.2.2.2.2.2.1 s l i
    rw [priorCast]
    have a := (ceil _ _ (mul_nonneg z.1 (Nat.cast_nonneg _))).mp r.1
    exact ⟨a.1,a.2,by exact_mod_cast r.2.1⟩
  · intro s l k i e
    have r := hh s l k i e
    have u := congrArg (Nat.cast : Nat → ℝ) r.2.2.1
    rw [Nat.cast_add,Nat.cast_add] at u
    rw [priorCast]
    exact ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (x.board s l k i)],by exact_mod_cast r.2.2.2.1⟩
  · intro s l k i endp
    by_cases e : k.val<x.count l
    · have r := hh s l k i e
      have a := r.1
      rw [((hd.2.2.2.2.2.1 s l i).2.2 endp).1,one_mul,Nat.ceil_natCast] at a
      have b := r.2.2.1
      have c := r.2.2.2.2.1 endp
      exact_mod_cast (show x.board s l k i+x.load s l k i=0 by omega)
    · simp [(ho s l k i e).1,(ho s l k i e).2.2]
  · intro s l i t z _
    apply nonneg
    intro k _
    rw [show B d x l i k=(boardAt d x l k i:ℝ) by simp [B,boardAt]]
    exact (qlater d x w hd hw s l i _).mpr (hp.2 s l i _)
  · intro s l i k e
    exact (qboard d x w hd hw s l k i).mpr (hh s l k i e).2.2.2.2.2
  · rintro s t z ⟨rfl,ez⟩
    rw [(mv d x w s t z.val).2 hf ez,zero_add]
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => (onTrain d x ord hp s l k t z.val).2 hf ez
def rail (p : Parameter) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with accepts := fun d => valid d ∧ orderOK d ∧ 0<p.lines }
theorem fullClaim : ∀ p, PlanGraph.Equivalent (rail p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    obtain ⟨f,e,a⟩ := maxTime d x hd.1 hd.2.2
    have u := assigned d x hd.1
    exact ⟨(x,assign d x,f),(bind d x _ f).mpr (forward d x _ hd.1 hd.2.1 h.1 h.2 u f e a),rfl,
      bill d x _ hd.1 u a (pad d x h.2)⟩
  · rintro d hd ⟨x,w,f⟩ h
    have r := (bind d x w f).mp h
    have a := back d x w hd.1 f r
    have u := r.2.2.2.2.2.2.2.1
    have b := r.2.2.2.2.2.2.2.2.2.2.1.2
    exact ⟨x,a,rfl,(bill d x w hd.1 u b (pad d x a.2)).symm⟩
end Metro
end
#print axioms Metro.bind
#print axioms Metro.fullClaim

#check Metro.bind
#check Metro.fullClaim
