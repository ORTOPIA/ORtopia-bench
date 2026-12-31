import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FrozenTree
open PlanGraph AgreedTourCount Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5800
variable {p : Parameter}
abbrev Stop (p : Parameter) := S p × Finset (Route p)
def sat (i : S p) : Node p := Sum.inr (Sum.inl i)
def cust (i : C p) : Node p := Sum.inr (Sum.inr i)
def pair {α β : Type} (root : β) (f : α → β) (u v : β) : Prop :=
  (∃ i, (u=root ∧ v=f i) ∨ (v=root ∧ u=f i)) ∨
    (∃ i j, i ≠ j ∧ u=f i ∧ v=f j)
def adjacent {β : Type} (P : β → β → Prop) (w : List β) :=
  ∀ (b : List β) u v a, w = b ++ u :: v :: a → P u v

theorem headPair {β : Type} (P : β → β → Prop) (u v : β) (xs : List β)
    (h : P u v) (rest : adjacent P (v::xs)) : adjacent P (u::v::xs) := by
  intro b j k a e
  cases b with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    rw [← e.1,← e.2.1]
    exact h
  | cons l b => exact rest b j k a (List.cons.inj e).2

theorem cyclePairs {α β : Type} (root : β) (f : α → β) (l : List α)
    (hne : 1 ≤ l.length) (nd : l.Nodup) :
    adjacent (pair root f) (root :: (l.map f ++ [root])) := by
  have tail : ∀ i : α, ∀ r : List α, (i::r).Nodup →
      adjacent (pair root f) (f i :: (r.map f ++ [root])) := by
    intro i r
    induction r generalizing i with
    | nil =>
      intro _
      apply headPair (pair root f) (f i) root [] (Or.inl ⟨i,Or.inr ⟨rfl,rfl⟩⟩)
      intro b u v a e
      have h := congrArg List.length e
      simp at h
      omega
    | cons j r ih =>
      intro h
      obtain ⟨no,sub⟩ := List.nodup_cons.mp h
      exact headPair (pair root f) (f i) (f j) (r.map f ++ [root]) (Or.inr ⟨i,j,fun eq => no (by simp [eq]),rfl,rfl⟩) (ih j sub)
  cases l with
  | nil => simp at hne
  | cons i r => exact headPair (pair root f) root (f i) (r.map f ++ [root]) (Or.inl ⟨i,Or.inl ⟨rfl,rfl⟩⟩) (tail i r nd)

def used (e : Finset (Node p)) (w : List (Node p)) :=
  ∃ b u v a, w = b ++ u :: v :: a ∧ e = {u} ∪ {v}

theorem represented (e : Finset (Node p)) (s t : Node p) (r : List (Node p)) :
    e ∈ edges s t r ↔ used e (t::(r++[s])) := by
  induction r generalizing t with
  | nil =>
    simp only [edges,Finset.mem_singleton,List.nil_append]
    constructor
    · rintro rfl
      exact ⟨[],t,s,[],rfl,by ext; simp⟩
    · rintro ⟨b,u,v,a,h,d⟩
      cases b with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at h
        ext; simp [d,h.1,h.2.1]
      | cons c b =>
        have g := congrArg List.length h
        simp at g
        omega
  | cons i r ih =>
    rw [edges,Finset.mem_insert,ih]
    constructor
    · rintro (rfl|⟨b,u,v,a,z,h⟩)
      · exact ⟨[],t,i,r++[s],rfl,by ext; simp⟩
      · exact ⟨t::b,u,v,a,congrArg (List.cons t) z,h⟩
    · rintro ⟨b,u,v,a,h,d⟩
      cases b with
      | nil =>
        simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
        left
        ext; simp [d,h.1,h.2.1]
      | cons c b => exact Or.inr ⟨b,u,v,a,(List.cons.inj h).2,d⟩

theorem objective (d : Input p) (x : Plan p) :
    (WholeReference.model p).value d x = (submitted p).value d x := by
  classical
  dsimp only [WholeReference.model,model,submitted]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter]
  unfold treeCost
  congr 1
  ext e
  simp only [treeEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
    Finset.mem_biUnion,represented]
  exact Iff.rfl

attribute [local instance] Classical.propDecidable

def countVisits (t : Tree p) (c : C p) :=
  ∑ z ∈ t.calls.toFinset, ∑ r ∈ z.2, if c ∈ r.toFinset then (1:ℕ) else 0

theorem visitCount (t : Tree p) (c : C p) (a : (t.calls.map Prod.fst).Nodup)
    (b : ∀ z ∈ t.calls.toFinset, ∀ r ∈ z.2, r.Nodup) :
    visits t c = countVisits t c := by
  unfold visits countVisits
  rw [← List.sum_toFinset _ (List.Nodup.of_map _ a)]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro r hr
  simp only [List.count_eq_of_nodup (b z hz r hr),List.mem_toFinset]

theorem coveredOnce (t : Tree p) (c : C p) (h : countVisits t c ≤ 1) :
    countVisits t c = if (∃ z ∈ t.calls.toFinset, ∃ r ∈ z.2, c ∈ r.toFinset) then 1 else 0 := by
  classical
  split
  · rename_i hit
    obtain ⟨z,hz,r,hr,e⟩ := hit
    apply le_antisymm h
    let f := fun y : Route p => if c ∈ y.toFinset then (1:ℕ) else 0
    have first : 1 ≤ ∑ y ∈ z.2, f y := by
      calc
        1 = f r := (if_pos e).symm
        _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
    exact first.trans (Finset.single_le_sum (f:=fun b : Stop p => ∑ y ∈ b.2, f y) (fun _ _ => Nat.zero_le _) hz)
  · rename_i miss
    exact Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun r hr =>
      if_neg (fun h => miss ⟨z,hz,r,hr,h⟩)

theorem ratio (d : Input p) (hd : 0 < d.secondCapacity) :
    theta d * d.secondCapacity ≤ d.firstCapacity ∧
    d.firstCapacity < (theta d).succ * d.secondCapacity :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)⟩

/-- The reference enforces a common ceiling. Comparing an integer to that
    ceiling is equivalent to the submitted real-valued lower bound. -/
theorem meanBound (d : Input p) (q : ℝ) (n : Nat) (c : consensus d q n) (y : Nat) :
    n ≤ y ↔ quantity d Finset.univ / ((theta d:ℝ)*q) ≤ (y:ℝ) := by
  constructor
  · intro h
    exact c.1.1.trans (by exact_mod_cast h)
  · intro h
    by_contra g
    have h' : (y:ℝ)+1 ≤ n := by exact_mod_cast (show y+1 ≤ n by omega)
    rcases c.1.2 with rfl|lt
    · omega
    · linarith

theorem optimal (d : Input p) (q : ℝ) (r : scan d q) :
    (∃ s, quantity d s = q ∧ d.level ≤ probability d s) ∧
    ∀ s, d.level ≤ probability d s → quantity d s ≤ q := by
  obtain ⟨⟨_,_,h,_⟩,b⟩ := r
  exact ⟨h,fun s hs => le_of_not_gt fun a => not_lt_of_le hs (b s a)⟩

theorem forward (d : Input p) (x : Plan p) (hd : (model p).accepts d)
    (hx : (model p).feasible d x) : (submitted p).feasible d x := by
  have pos := hd.2.2.2.1
  obtain ⟨lo,hi⟩ := ratio d pos
  have vc (t : Tree p) (ht : t ∈ x) (c : C p) :
      visits t c = countVisits t c :=
    visitCount t c (hx.1 t ht).2.1 (fun z hz r hr =>
      ((hx.1 t ht).2.2.2.2 z (List.mem_toFinset.mp hz) r hr).2.1)
  have one (t : Tree p) (ht : t ∈ x) (c : C p) : countVisits t c ≤ 1 :=
    (vc t ht c) ▸ (hx.1 t ht).2.2.2.1 c
  refine ⟨?_,?_,?_,⟨theta d,lo,hi,?_⟩,?_,?_⟩
  · intro t ht
    have v := hx.1 t ht
    have a : 1 ≤ (t.calls.map Prod.fst).length := by
      rw [List.length_map]
      cases e : t.calls with
      | nil => exact (v.1 e).elim
      | cons i r => simp
    exact ⟨a,v.2.1,cyclePairs (Sum.inl t.depot : Node p) sat _ a v.2.1⟩
  · intro t ht z hz r hr
    have v := (hx.1 t ht).2.2.2.2 z (List.mem_toFinset.mp hz) r hr
    have a : 1 ≤ r.length := by
      cases e : r with
      | nil => exact (v.1 e).elim
      | cons i b => simp
    exact ⟨a,v.2.1,cyclePairs (sat z.1) cust r a v.2.1,v.2.2⟩
  · exact one
  · intro t ht
    have v := hx.1 t ht
    rw [List.sum_toFinset _ (List.Nodup.of_map _ v.2.1)]
    exact v.2.2.1
  · intro c
    refine Eq.trans (Finset.sum_congr rfl ?_) (hx.2.1 c)
    intro t ht
    exact ((vc t ht c).trans (coveredOnce t c (one t ht c))).symm
  · obtain ⟨q,n,hq,hs,hc,ha⟩ := hx.2.2
    obtain ⟨⟨s,he,hp⟩,maxi⟩ := optimal d q hs
    have hp' : 0 < theta d := (Nat.le_div_iff_mul_le pos).mpr (by
      change 1 * d.secondCapacity ≤ d.firstCapacity
      rw [one_mul]
      exact hd.2.2.2.2.1.le)
    refine ⟨theta d,lo,hi,s,hp,?_,?_,?_⟩
    · exact fun r hr => (maxi r hr).trans_eq he.symm
    · change (theta d:ℝ)*quantity d s ≠ 0
      rw [he]
      positivity
    · change quantity d Finset.univ / ((theta d:ℝ)*quantity d s) ≤ (x.card:ℝ)
      rw [he]
      exact (meanBound d q n hc x.card).mp ha

/-- The reference domain supplies a successful positive scan point.
    Every maximum set in the submission has exactly its quantity. -/
theorem reverse (d : Input p) (x : Plan p) (hd : (model p).accepts d)
    (hx : (submitted p).feasible d x) : (model p).feasible d x := by
  obtain ⟨a,b,u,⟨k,hlo,hhi,capacity⟩,cover,last⟩ := hx
  have hk : theta d = k := Nat.div_eq_of_lt_le hlo hhi
  have vc (t : Tree p) (ht : t ∈ x) (c : C p) :
      visits t c = countVisits t c :=
    visitCount t c (a t ht).2.1 (fun z hz r hr => (b t ht z hz r hr).2.1)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have ord : (t.calls.map Prod.fst).Nodup := (a t ht).2.1
    refine ⟨?_,ord,?_,?_,?_⟩
    · intro eq
      have m := (a t ht).1
      simp [eq] at m
    · rw [hk,← List.sum_toFinset _ (List.Nodup.of_map _ ord)]
      exact capacity t ht
    · intro c
      rw [vc t ht c]
      exact u t ht c
    · intro z hz r hr
      have v := b t ht z (List.mem_toFinset.mpr hz) r hr
      refine ⟨?_,v.2.1,v.2.2.2⟩
      intro e
      have h := v.1
      simp [e] at h
  · intro c
    refine Eq.trans (Finset.sum_congr rfl ?_) (cover c)
    intro t ht
    exact (vc t ht c).trans (coveredOnce t c (u t ht c))
  · obtain ⟨q,n,hq,hs,hc⟩ := hd.2.2.2.2.2.2.2.2.2.2
    obtain ⟨⟨s,he,hp⟩,maxi⟩ := optimal d q hs
    obtain ⟨m,hl,hh,r,hr,best,_,bound⟩ := last
    have hm : theta d = m := Nat.div_eq_of_lt_le hl hh
    have hq' : quantity d r = q := le_antisymm (maxi r hr) (he ▸ best s hp)
    refine ⟨q,n,hq,hs,hc,(meanBound d q n hc x.card).mpr ?_⟩
    rw [hm,← hq']
    exact bound

theorem equivalent (p : Parameter) : Equivalent (WholeReference.model p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d hd y z
  constructor
  · rintro ⟨x,hx,ho,hv⟩
    exact ⟨x,forward d x hd hx,ho,(objective d x).symm.trans hv⟩
  · rintro ⟨x,hx,ho,hv⟩
    exact ⟨x,reverse d x hd hx,ho,(objective d x).trans hv⟩

end
end FrozenTree
#print axioms FrozenTree.cyclePairs
#print axioms FrozenTree.represented
#print axioms FrozenTree.objective
#print axioms FrozenTree.visitCount
#print axioms FrozenTree.coveredOnce
#print axioms FrozenTree.ratio
#print axioms FrozenTree.meanBound
#print axioms FrozenTree.optimal
#print axioms FrozenTree.forward
#print axioms FrozenTree.reverse
#print axioms FrozenTree.equivalent
