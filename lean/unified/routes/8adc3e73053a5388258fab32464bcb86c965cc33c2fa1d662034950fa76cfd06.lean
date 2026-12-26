import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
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
-- import Mathlib.Data.Fintype.Card
-- import Mathlib.Data.Finset.Powerset
namespace Dispatch
open AgreedTourCount Finset
variable {p : Parameter} {d : Input p}
def words {α : Type} [DecidableEq α] (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((s ×ˢ words s n).image fun z => z.1::z.2)
theorem within {α : Type} [DecidableEq α] (s : Finset α) {l : List α} {n : ℕ}
    (h : l.length ≤ n) (k : ∀ x ∈ l, x ∈ s) : l ∈ words s n := by
  induction n generalizing l with
  | zero =>
    have e := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [words,e]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      rw [words]
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨(a,l),mem_product.mpr ⟨k a (by simp),
        ih (Nat.le_of_succ_le_succ h) (fun x e => k x (List.mem_cons_of_mem _ e))⟩,rfl⟩
def routePool (p : Parameter) := words (univ : Finset (C p)) p.customers
def stops (p : Parameter) := (univ : Finset (S p)) ×ˢ (routePool p).powerset
def allTrees (p : Parameter) : Finset (Tree p) :=
  ((univ : Finset (D p)) ×ˢ words (stops p) p.satellites).image (fun a => ⟨a.1,a.2⟩)
def hits (t : Tree p) (c : C p) :=
  (t.calls.map fun a => ∑ r ∈ a.2, if c ∈ r then (1:ℕ) else 0).sum
def routes (d : Input p) (t : Tree p) :=
  ∀ a ∈ t.calls,∀ r ∈ a.2,r≠[] ∧ r.Nodup ∧ d.level ≤ probability d r.toFinset
def tour (d : Input p) (t : Tree p) :=
  t.calls≠[] ∧ (t.calls.map Prod.fst).Nodup ∧ routes d t ∧
  (t.calls.map (fun a => a.2.card)).sum ≤ theta d ∧ ∀ c,hits t c ≤ 1
theorem sameVisits (t : Tree p) (ht : routes d t) (c : C p) : hits t c = visits t c := by
  unfold hits visits
  apply congrArg List.sum
  apply List.map_congr
  intro a ha
  apply sum_congr rfl
  intro r hr
  by_cases e : c ∈ r
  · rw [if_pos e,List.count_eq_one_of_mem (ht a ha r hr).2.1 e]
  · rw [if_neg e,List.count_eq_zero_of_not_mem e]
theorem eligible (d : Input p) (t : Tree p) : tour d t ↔ valid d t := by
  constructor
  · rintro ⟨a,b,e,c,h⟩
    exact ⟨a,b,c,fun i => (sameVisits t e i) ▸ h i,e⟩
  · rintro ⟨a,b,c,h,e⟩
    exact ⟨a,b,e,c,fun i => (sameVisits t e i).symm ▸ h i⟩
def choices (d : Input p) := (allTrees p).filter (tour d)
theorem available (d : Input p) (t : Tree p) : t ∈ choices d ↔ valid d t := by
  rw [choices,mem_filter,eligible,and_iff_right_iff_imp]
  intro h
  apply mem_image.mpr
  refine ⟨(t.depot,t.calls),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩
  apply within
  · simpa [S] using h.2.1.length_le_card
  intro a ha
  refine mem_product.mpr ⟨mem_univ _,mem_powerset.mpr ?_⟩
  intro r hr
  exact within _ (by simpa [C] using (h.2.2.2.2 a ha r hr).2.1.length_le_card) (fun _ _ => mem_univ _)
def encode (a : Plan p) : Tree p → Bool := fun t => decide (t∈a)
def select (d : Input p) (x : Tree p → Bool) := (choices d).filter fun t => x t=true
theorem recover {a : Plan p} (h : ∀ t∈a,valid d t) : select d (encode a)=a := by
  ext t
  simp [select,encode,available]; exact h t
theorem recoverBit (d : Input p) (x : Tree p → Bool) (t : Tree p) (h : tour d t) :
    encode (select d x) t = x t := by
  simp [encode,select,available,(eligible d t).mp h]
theorem oneCount {t : Tree p} (ht : valid d t) (c : C p) :
    (if 0 < hits t c then 1 else 0) = visits t c := by
  have bound := ht.2.2.2.1 c
  rw [sameVisits t ht.2.2.2.2 c]
  split <;> omega
theorem coverage (d : Input p) (x : Tree p → Bool) (c : C p) :
    (∑ t ∈ choices d,if x t=true then (if 0 < hits t c then 1 else 0) else 0) =
      ∑ t ∈ select d x,visits t c := by
  rw [← sum_filter]
  apply sum_congr rfl
  intro t ht
  exact oneCount ((available d t).mp (mem_filter.mp ht).1) c

theorem sameScan {q q' : ℝ} (h : scan d q) (h' : scan d q') : q=q' := by
  obtain ⟨_,_,⟨s,a,b⟩,_⟩ := h.1
  obtain ⟨_,_,⟨t,c,k⟩,_⟩ := h'.1
  exact le_antisymm (by rw [← a]; exact le_of_not_gt (fun g => b.not_lt (h'.2 s g)))
    (by rw [← c]; exact le_of_not_gt (fun g => k.not_lt (h.2 t g)))
theorem ceilUnique {v : ℝ} {n m : ℕ} (h : ceiling v n) (k : ceiling v m) : n=m := by
  have le : ∀ a b : ℕ,ceiling v a → ceiling v b → a ≤ b := by
    intro a b ha hb
    by_contra! e
    rcases ha.2 with z|z
    · omega
    have t : (b:ℝ)+1 ≤ a := by exact_mod_cast e
    linarith [hb.1]
  exact le_antisymm (le n m h k) (le m n k h)
-- The submitted μ_c remains unbound in isolation. Every choice of a customer
-- on a consensus instance must yield the same ceiling, without fixing c.
def lower (d : Input p) (c : C p) (n : Nat) :=
  ∃ q,0<q ∧ scan d q ∧ ceiling ((∑ _ : C p,mean d c)/((theta d:ℝ)*q)) n
theorem count (hd : (gold p).accepts d) (c : C p) (n : Nat) :
    lower d c n ↔ ∃ q,0<q ∧ scan d q ∧ consensus d q n := by
  have val : (∑ _ : C p,mean d c) = (p.customers:ℝ)*mean d c := by simp [C]
  unfold lower
  rw [val]
  constructor
  · rintro ⟨q,a,b,h⟩
    obtain ⟨z,m,_,hz,k⟩ := hd.2.2.2.2.2.2.2.2.2.2
    obtain rfl := sameScan b hz
    obtain rfl := ceilUnique h (k.2 c)
    exact ⟨q,a,b,k⟩
  · rintro ⟨q,a,b,k⟩
    exact ⟨q,a,b,k.2 c⟩
def original (p : Parameter) (c : C p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Tree p → Bool
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ i,(∑ t ∈ choices d,if x t=true then (if 0<hits t i then 1 else 0) else 0)=(1:Nat)) ∧
    ∃ n,lower d c n ∧ n ≤ (∑ t ∈ choices d,if x t=true then (1:Nat) else 0)
  observe := select
  value := fun d x => ∑ t ∈ choices d,if x t=true then (∑ e ∈ treeEdges t,d.price e) else 0
  sense := .min
theorem law (hd : (gold p).accepts d) (c : C p) (x : Tree p → Bool) :
    (original p c).feasible d x ↔ (gold p).feasible d (select d x) := by
  have size : (∑ t ∈ choices d,if x t=true then (1:Nat) else 0)=(select d x).card := by
    rw [← sum_filter]; simp [select]
  simp only [original,coverage,size,count hd,gold,WholeReference.model,model]
  constructor
  · rintro ⟨k,n,⟨q,a,b,v⟩,u⟩
    exact ⟨fun t ht => (available d t).mp (mem_filter.mp ht).1,k,q,n,a,b,v,u⟩
  · rintro ⟨_,k,q,n,a,b,v,u⟩
    exact ⟨k,n,⟨q,a,b,v⟩,u⟩
theorem cost (d : Input p) (c : C p) (x : Tree p → Bool) :
    (original p c).value d x=(gold p).value d (select d x) := by
  simp only [original,gold,WholeReference.model,model,select,treeCost,sum_filter]
end Dispatch
open Dispatch
theorem effective (p : GParam) (c : AgreedTourCount.C p) : PlanGraph.Equivalent (gold p) (original p c) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd a ha
    have e := recover (a:=a) (d:=d) ha.1
    have q := law hd c (encode a)
    have u := cost d c (encode a)
    rw [e] at q u
    exact ⟨encode a,q.mpr ha,e,u⟩
  · intro d hd x hx
    exact ⟨select d x,(law hd c x).mp hx,rfl,(cost d c x).symm⟩
end
#print axioms Dispatch.available
#print axioms Dispatch.recover
#print axioms Dispatch.recoverBit
#print axioms Dispatch.coverage
#print axioms Dispatch.count
#print axioms Dispatch.law
#print axioms Dispatch.cost
#print axioms effective


#check Dispatch.available
#check Dispatch.recover
#check Dispatch.recoverBit
#check Dispatch.coverage
#check Dispatch.count
#check Dispatch.law
#check Dispatch.cost
#check effective
