import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Nodup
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
-- import Mathlib.Data.List.Nodup
open WholeReference
open private WholeReference.transfer WholeReference.chain WholeReference.startSlot WholeReference.finish WholeReference.tripFeasible WholeReference.tripDistance WholeReference.countTrips from WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev Visits (p : GParam) := List (I p × ℝ)
theorem sumIndex {X : Type} (f : X → ℝ) (cs : List X) :
    (cs.map f).sum = ∑ i : Fin cs.length, f (cs.get i) := by
  induction cs with
  | nil => simp
  | cons j rest ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change _ = ∑ i : Fin (rest.length + 1), f ((j :: rest).get i)
    rw [Fin.sum_univ_succ]
    rfl

theorem uniqueLegs {X Y : Type} (f : X → Y) (cs : List X) :
    (cs.map f).Nodup ↔ (∀ i j : Fin cs.length, i ≠ j → f (cs.get i) ≠ f (cs.get j)) := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij he
    let ii : Fin (cs.map f).length := ⟨i,by simp⟩
    let jj : Fin (cs.map f).length := ⟨j,by simp⟩
    have k : ii = jj := h (by simpa only [List.get_map] using he)
    have kx := congrArg Fin.val k; exact hij (Fin.ext kx)
  · intro h i j e
    simp only [List.get_map] at e
    by_contra n
    exact h _ _ (fun eq => by have z := congrArg Fin.val eq; exact n (Fin.ext z)) e

def indexed (d : GInput p) (r : ℝ) (i : N p) (t : ℝ) (l : Visits p) : Prop :=
  (l = [] → r = t + WholeReference.transfer d i none) ∧
  (∀ a : Fin l.length, (l.get a).2 ≥ d.earliest (l.get a).1 ∧
     (l.get a).2 ≤ d.latest (l.get a).1 ∧
     (a.val = 0 → (l.get a).2 ≥ t + WholeReference.transfer d i (some (l.get a).1)) ∧
     (a.val + 1 = l.length → r = (l.get a).2 + WholeReference.transfer d (some (l.get a).1) none)) ∧
  (∀ a b : Fin l.length, a.val + 1 = b.val →
     (l.get b).2 ≥ (l.get a).2 + WholeReference.transfer d (some (l.get a).1) (some (l.get b).1))

theorem compact (d : GInput p) (r : ℝ) (i : N p) (t : ℝ) (l : Visits p) :
    WholeReference.chain d r i t l ↔ indexed d r i t l := by
  induction l generalizing i t with
  | nil => simp [WholeReference.chain,indexed]
  | cons j rest ih =>
    rcases j with ⟨j,b⟩
    rw [WholeReference.chain,ih]
    simp only [indexed,List.length_cons,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,
      List.get_cons_zero,List.get_cons_succ,Nat.succ.injEq,Nat.succ_ne_zero,Nat.add_one_ne_zero,
      false_implies,forall_const,true_implies,List.cons_ne_nil,and_true,true_and,forall_and,
      Nat.add_one,eq_comm (a := 0),List.length_eq_zero,ge_iff_le]
    tauto

theorem bounds (d : GInput p) (hd : (gold p).accepts d) (r : ℝ) (i : N p) (t : ℝ)
    (l : Visits p) (h : WholeReference.chain d r i t l) :
    t ≤ r ∧ ∀ a : Fin l.length,t ≤ (l.get a).2 ∧ (l.get a).2 ≤ r := by
  have f (m n : N p) : 0 ≤ WholeReference.transfer d m n := by
    refine add_nonneg ?_ (hd.2.2.2.2.1 m n).1
    cases m with
    | none => exact le_rfl
    | some u => exact (hd.2.2.2.1 u).2.1
  induction l generalizing i t with
  | nil =>
    rw [WholeReference.chain] at h
    exact ⟨(le_add_of_nonneg_right (f i none)).trans h.symm.le, fun a => Fin.elim0 a⟩
  | cons j rest ih =>
    rcases j with ⟨j,b⟩
    rw [WholeReference.chain] at h
    have tb := (le_add_of_nonneg_right (f i (some j))).trans h.1
    obtain ⟨br,q⟩ := ih _ _ h.2.2.2
    refine ⟨tb.trans br,?_⟩
    simp only [List.length_cons,Fin.forall_fin_succ,List.get_cons_zero,List.get_cons_succ]
    exact ⟨⟨tb,br⟩, fun a => ⟨tb.trans (q a).1,(q a).2⟩⟩

def indexedDistance (d : GInput p) (i : N p) (l : Visits p) : ℝ :=
  ∑ a : Fin l.length,
    ((if a.val = 0 then d.distance i (some (l.get a).1) else 0) +
    (if a.val+1 = l.length then d.distance (some (l.get a).1) none else 0) +
    ∑ b : Fin l.length, if a.val+1 = b.val then d.distance (some (l.get a).1) (some (l.get b).1) else 0)

theorem mileage (d : GInput p) (i : N p) (l : Visits p) :
    WholeReference.tripDistance d i l =
     (if l = [] then d.distance i none else 0) + indexedDistance d i l := by
  induction l generalizing i with
  | nil => simp [WholeReference.tripDistance,indexedDistance]
  | cons j rest ih =>
    rcases j with ⟨j,b⟩
    rw [WholeReference.tripDistance,ih]
    simp only [indexedDistance,List.length_cons, Fin.sum_univ_succ, Fin.val_zero,Fin.val_succ,
      List.get_cons_zero,List.get_cons_succ,Nat.succ.injEq,Nat.succ_ne_zero,Nat.add_one_ne_zero,
      if_false,if_true,List.cons_ne_nil,zero_add,add_zero,
      Nat.add_one,eq_comm (a := 0),List.length_eq_zero,Finset.sum_add_distrib,Finset.sum_const_zero]
    ring!

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  have memEq (i : I p) (l : Visits p) :
      i ∈ l.map Prod.fst ↔ ∃ a : Fin l.length,(l.get a).1 = i := by
    rw [List.mem_map]
    exact ⟨fun ⟨v,h,e⟩ => by obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h; exact ⟨j,e⟩,
      fun ⟨j,e⟩ => ⟨l.get j,List.get_mem l j.val j.isLt,e⟩⟩
  dsimp only [gold,WholeReference.model,submitted]
  apply and_congr
  · apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    unfold WholeReference.tripFeasible
    dsimp only
    rw [sumIndex]
    constructor
    · rintro ⟨ne,nd,cap,t0,ok,fl,beg,len,last⟩
      obtain ⟨tr,q⟩ := bounds d hd _ _ _ _ ok
      obtain ⟨_,w,link⟩ := (compact d _ _ _ _).mp ok
      have r0 := t0.trans tr
      have rh := beg.trans (((hd.2.2.2.2.2 _).1).trans (hd.2.2.2.2.2 _).2)
      refine ⟨⟨List.length_pos.mpr ne,?_,(uniqueLegs _ _).mp nd⟩,⟨t0,tr.trans rh⟩,
        ⟨r0,rh⟩,cap,?_,?_,fl,beg,⟨?_,last⟩,len⟩
      · simpa only [List.length_map,I,Fintype.card_fin] using nd.length_le_card
      · intro i
        refine ⟨⟨t0.trans (q i).1,(q i).2.trans rh⟩,?_⟩
        simpa only [WholeReference.transfer,Option.elim,zero_add,add_assoc] using w i
      · simpa only [WholeReference.transfer,Option.elim,add_assoc] using link
      · exact (mul_nonneg (Nat.cast_nonneg _) hd.1.le).trans (hd.2.2.2.2.2 _).1
    · rintro ⟨⟨pos,_,nd⟩,⟨t0,_⟩,_,cap,w,link,fl,beg,⟨_,last⟩,len⟩
      have ne := List.length_pos.mp pos
      refine ⟨ne,(uniqueLegs _ _).mpr nd,cap,t0,(compact d _ _ _ _).mpr ?_,fl,beg,len,last⟩
      refine ⟨fun e => (ne e).elim,?_,?_⟩
      · intro i
        simpa only [WholeReference.transfer,Option.elim,zero_add,add_assoc] using (w i).2
      · simpa only [WholeReference.transfer,Option.elim,add_assoc] using link
  · simp only [WholeReference.countTrips,WholeReference.finish,memEq,Finset.sum_boole,Nat.cast_le,
      Nat.cast_eq_one,and_imp]
    have eqs (P Q : Trip p → Prop) [DecidablePred P] [DecidablePred Q] (pq : ∀ t, P t ↔ Q t) :
        (x.filter P).card = (x.filter Q).card := by
      apply congrArg Finset.card
      ext t
      simp [pq]
    apply and_congr
    · apply forall_congr'
      intro i
      exact iff_of_eq (congrArg (· = (1 : ℕ)) (eqs _ _ (fun t => Iff.rfl)))
    apply and_congr
    · apply forall_congr'
      intro t
      apply forall_congr'
      intro h
      apply forall_congr'
      intro h'
      exact iff_of_eq (congrArg (· ≤ d.fleet) (@eqs _ _ (fun _ => Classical.propDecidable _) _ (fun a => Iff.rfl)))
    · apply forall_congr'
      intro u
      exact iff_of_eq (congrArg (· ≤ d.unloadingPositions) (@eqs _ _ (fun _ => Classical.propDecidable _) _ (fun a => Iff.rfl)))

theorem cost (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,WholeReference.model,submitted]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mileage,if_neg (h.1 a ha).1,zero_add]
  rfl

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d hd x).mp h,rfl,(cost d x h).symm⟩
  · intro d hd x h
    have q := (same d hd x).mpr h
    exact ⟨x,q,rfl,cost d x q⟩
end
#print axioms compact
#print axioms bounds
#print axioms mileage
#print axioms same
#print axioms fullClaim





#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check compact
#check bounds
#check mileage
#check same
#check fullClaim
