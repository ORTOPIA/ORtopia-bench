import PlanGraph
import GraphTransfer
import Predicates
open WholeReference
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
open Pilot ModelJudge
namespace GraphFormula
variable {I B V : Type}
-- This lemma changes only the coordinates of the pinned reference. It
-- transports both polarities without assuming any submitted input predicate.
theorem coordinates {r s t : Model I B V} (h : ModelJudge.Equivalent r s) :
    PlanGraph.Equivalent r t ↔ PlanGraph.Equivalent s t := by
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨h.1.symm.trans hs, ?_⟩
    intro d hd plan value
    have hr := (h.2.1 d).mpr hd
    have hq : PlanGraph.Reachable r d plan value ↔ PlanGraph.Reachable s d plan value :=
      ⟨fun z => ((h.2.2 d plan value).mp ⟨hr,z⟩).2,
       fun z => ((h.2.2 d plan value).mpr ⟨hd,z⟩).2⟩
    exact hq.symm.trans (hg d hr plan value)
  · rintro ⟨hs,hg⟩
    refine ⟨h.1.trans hs, ?_⟩
    intro d hd plan value
    have hs' := (h.2.1 d).mp hd
    have hq : PlanGraph.Reachable r d plan value ↔ PlanGraph.Reachable s d plan value :=
      ⟨fun z => ((h.2.2 d plan value).mp ⟨hd,z⟩).2,
       fun z => ((h.2.2 d plan value).mpr ⟨hs',z⟩).2⟩
    exact hq.trans (hg d hs' plan value)
end GraphFormula
open GraphFormula


private abbrev goldModel := gradingModel
private abbrev userModel := submitted

private theorem graphIndicator01 (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1) := by
  by_cases h : P <;> simp [h]


-- A pair of endpoint selectors reduces a finite double sum to one cell.
private theorem graphCell {m n : ℕ} (a : Fin m) (b : Fin n) (f : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, if a = i ∧ b = j then f i j else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem graphForallCell {m n : ℕ} (a : Fin m) (b : Fin n)
    (f : Fin m → Fin n → Prop) :
    (∀ i j, a = i ∧ b = j → f i j) ↔ f a b := by
  constructor
  · exact fun h => h a b ⟨rfl, rfl⟩
  · rintro h i j ⟨rfl, rfl⟩
    exact h

private theorem graphForallIndex {m : ℕ} (a : Fin m) (f : Fin m → Prop) :
    (∀ i, a = i → f i) ↔ f a := by
  constructor
  · exact fun h => h a rfl
  · rintro h i rfl
    exact h

private theorem graphForallTrue (α : Sort _) : (∀ _ : α, True) ↔ True :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩

private theorem graphBitLe (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) ≤ (if Q then (1 : ℝ) else 0)) ↔ (P → Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphBitOff (b : Bool) :
    ((if b = true then (1 : ℝ) else 0) = 0) ↔ b = false := by
  cases b <;> simp

private theorem graphSelectCost (v : ℝ) (P : Prop) [Decidable P] :
    v * (if P then (1 : ℝ) else 0) = if P then v else 0 := by
  by_cases h : P <;> simp [h]

private theorem graphSelectCostFilter (v : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] :
    v * (if P then (if Q then (1 : ℝ) else 0) else 0) = if Q ∧ P then v else 0 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]


private theorem samePlan (p : Parameter)
    (hs : (goldModel p).sense = (userModel p).sense)
    (hf : ∀ d x, (goldModel p).accepts d →
      ((goldModel p).feasible d x ↔ (userModel p).feasible d x))
    (hv : ∀ d x, (goldModel p).accepts d → (goldModel p).feasible d x →
      (goldModel p).value d x = (userModel p).value d x) :
    PlanGraph.Equivalent (goldModel p) (userModel p) := by
  refine ⟨hs, ?_⟩
  intro d hd plan value
  constructor
  · rintro ⟨x,hx,hp,hv'⟩
    exact ⟨x,(hf d x hd).mp hx,hp,(hv d x hd hx).symm.trans hv'⟩
  · rintro ⟨x,hx,hp,hv'⟩
    have hx' := (hf d x hd).mpr hx
    exact ⟨x,hx',hp,(hv d x hd hx').trans hv'⟩


-- A duration-d interval contains precisely d slots when its endpoint fits.
private theorem slotCount {n : ℕ} (t : Fin n) (l : ℕ) (fits : t.val+l ≤ n) :
    (∑ u : Fin n, if t.val ≤ u.val ∧ u.val < t.val+l then (1:ℝ) else 0) = (l:ℝ) := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _i : Fin l, (1:ℝ) := by
      symm
      apply Finset.sum_bij (fun i _ => (⟨t.val+i.val, by omega⟩ : Fin n))
      · intros i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i _ j _ he
        have := congrArg Fin.val he
        simp only at this
        exact Fin.ext (by omega)
      · intro u hu
        have hh := (Finset.mem_filter.mp hu).2
        exact ⟨⟨u.val-t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      · intros; rfl
    _ = _ := by simp

private theorem slotCover {n : ℕ} (t : Fin n) (l : ℕ) (b : Bool) (y : Fin n → Bool)
    (late : n < t.val + l → b = false) :
    (t.val + l ≤ n → (l:ℝ) * (if b then 1 else 0) ≤
      ∑ u, if t.val ≤ u.val ∧ u.val < t.val + l then (if y u then (1:ℝ) else 0) else 0) ↔
    (∀ u, t.val ≤ u.val ∧ u.val < t.val + l →
       (if b then (1:ℝ) else 0) ≤ (if y u then 1 else 0)) := by
  cases b with
  | false =>
    constructor
    · intro _ u _
      cases hy : y u <;> simp
    · intro _ _
      simp only [Bool.false_eq_true, ite_false, mul_zero]
      apply nativeSumNonnegative
      intro i
      split <;> first | exact le_rfl | split <;> norm_num
  | true =>
    have fits : t.val + l ≤ n := le_of_not_gt (fun h => by cases late h)
    simp only [fits, true_implies, eq_self, ite_true, mul_one]
    constructor
    · intro h u hu
      cases hy : y u with
      | true => simp
      | false =>
        have diff := nativeSumNonnegative (n:=n) (f:=fun i =>
          (if t.val ≤ i.val ∧ i.val < t.val+l then (1:ℝ) else 0) -
          (if t.val ≤ i.val ∧ i.val < t.val+l then (if y i then (1:ℝ) else 0) else 0) -
          (if i = u then (1:ℝ) else 0)) (by
            intro i
            by_cases he : i = u
            · subst i; simp [hu, hy]
            · simp only [if_neg he, sub_zero]; split <;> cases hi : y i <;> simp)
        simp only [Finset.sum_sub_distrib, slotCount t l fits] at diff
        have one : (∑ i, if i = u then (1:ℝ) else 0) = 1 := by simp
        rw [one] at diff
        linarith
    · intro h
      rw [← slotCount t l fits]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      split
      · rename_i hi
        have hh := h i hi
        cases hy : y i <;> norm_num [hy] at hh ⊢
      · rfl

private theorem stageStep (P : Fin 2 → Fin 2 → Prop) :
    (∀ a b : Fin 2, (a.val:ℝ)+1 < (b.val:ℝ)+1 → P a b) ↔ P 0 1 := by
  constructor
  · intro h
    exact h 0 1 (by norm_num)
  · intro h a b hab
    have hh : a.val < b.val := Nat.cast_lt.mp ((add_lt_add_iff_right (1:ℝ)).mp hab)
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    subst a; subst b; exact h

private theorem timeFinish {m n : ℕ} (f : Fin m → Fin n → ℝ)
    (l : ℝ) (one : (∑ i, ∑ j, f i j) = 1) :
    (∑ i, ∑ j, ((j.val:ℝ) + l) * f i j) = (∑ i, ∑ j, (j.val:ℝ) * f i j) + l := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, one, mul_one]


def onCoordinates : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  classical
  first
  | ortopia_try 50000 =>
    apply Finding.different
    intro h
    have bad := (h ((⟨1,1,1,3⟩ : Parameter))).1
    contradiction
  | ortopia_try 2000000 =>
    apply Finding.equivalent
    intro p
    apply samePlan
    · rfl
    · intro d x hd
      change _ ↔ actual_constraint p d x
      rw [cover_constraint p d x]
      all_goals first
        | rfl
        | ortopia_try 1200000 =>
          simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true, graphIndicator01, gt_iff_lt, ge_iff_le,
            SurgeryScore.stagePair, stageStep]
          simp only [graphBitOff, ← Nat.cast_add, Nat.cast_lt, Nat.cast_le]
          simp only [Nat.cast_add]
          constructor
          · rintro ⟨la, once, one, cov, load, total, doneT, dl, wait, closeR, closedR, extra,
              cap, nonL, nonC, nonE, nonO⟩
            have finish := fun i s => (timeFinish
              (fun r t => if x.start i s r t then (1:ℝ) else 0)
              (d.duration i s) (once i s)).symm.trans (doneT i s)
            refine ⟨la, once, one, ?_, ?_, total, fun i s => ⟨nonC i s, (finish i s).symm⟩,
              ?_, fun s r t => ⟨closeR s r t, closedR s r t⟩, fun s r => ⟨nonE s r, nonO s r, extra s r⟩⟩
            · intro i s r t
              exact (slotCover t (d.duration i s) (x.start i s r t) (x.occupied i s r)
                (la i s r t)).mp (cov i s r t)
            · intro s t
              refine ⟨?_, nonL s t, cap s t⟩
              rw [Finset.sum_comm]
              exact (load s t).symm
            · intro i
              linarith only [dl i, wait i, finish i 1]
          · rintro ⟨la, once, one, cov, load, total, doneT, wait, closedR, e⟩
            refine ⟨la, once, one, ?_, ?_, total, ?_, ?_, ?_, fun s r t => (closedR s r t).1,
              fun s r t => (closedR s r t).2, fun s r => (e s r).2.2, fun s t => (load s t).2.2,
              fun s t => (load s t).2.1, fun i s => (doneT i s).1, fun s r => (e s r).1, fun s r => (e s r).2.1⟩
            · intro i s r t
              exact (slotCover t (d.duration i s) (x.start i s r t) (x.occupied i s r)
                (la i s r t)).mpr (cov i s r t)
            · intro s t
              rw [Finset.sum_comm]
              exact (load s t).1.symm
            · intro i s
              exact (timeFinish (fun r t => if x.start i s r t then (1:ℝ) else 0)
                (d.duration i s) (once i s)).trans (doneT i s).2.symm
            · intro i
              linarith only [wait i, (doneT i 1).2]
            · intro i
              linarith only [wait i]
        | ortopia_try 180000 => (constructor <;> intro h <;> ortopia_from h)
        | ortopia_try 620000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 500000 =>
          simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, and_self, true_and, and_true, graphIndicator01, graphForallTrue, forall_and, ge_iff_le, gt_iff_lt]
          simp only [Finset.mul_sum, graphSelectCostFilter, graphSelectCost, graphBitLe, graphBitOff]
          constructor <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
          all_goals intros
          all_goals solve_by_elim
        | ortopia_try 80000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (norm_num [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true])
        | ortopia_try 12000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, and_self, true_and, and_true, and_assoc, and_comm, and_left_comm])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, actual_constraint, actual_objective, WholeReference.model, SurgeryScore.flag, and_true, true_and, and_self] at hd ⊢
          constructor <;> revert hd <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
    · intro d x hd hx
      change _ = actual_objective p d x
      rw [cover_objective p d x]
      all_goals first
        | rfl
        | ortopia_try 120000 =>
          simp only [actual_objective, sub10, gold18, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true, Finset.sum_add_distrib]
        | ortopia_try 620000 => (simp only [actual_objective, sub10, gold18, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 80000 => (simp only [actual_objective, sub10, gold18, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_objective, sub10, gold18, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 200000 => (simp only [actual_objective, sub10, gold18, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true] <;> (ring))
        | ortopia_try 200000 => (norm_num [actual_objective, sub10, gold18, WholeReference.model, SurgeryScore.flag, and_self, true_and, and_true])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          change (gradingModel p).feasible d x at hx
          rw [cover_constraint p d x] at hx
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, actual_constraint, actual_objective, WholeReference.model, SurgeryScore.flag, and_true, true_and, and_self] at hd hx ⊢
          revert hd hx
          simp only [and_imp]
          intros
          first | solve | simp_all | solve | linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel ((⟨1,1,1,3⟩ : Parameter))) (b := userModel ((⟨1,1,1,3⟩ : Parameter))) (⟨fun _ _ => 1,3,fun _ => 1,fun _ => 1⟩) ((⟨fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ _ _ => false,fun s (t : Fin 3) => if t.val=(if s.val=0 then 0 else 2) then 1 else 0,fun _ s => if s.val=0 then 1 else 3,fun _ _ => 3,fun _ _ => 0⟩ : Plan ⟨1,1,1,3⟩)) ?_ ?_ ?_ (h ((⟨1,1,1,3⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = ((⟨fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ _ _ => false,fun s (t : Fin 3) => if t.val=(if s.val=0 then 0 else 2) then 1 else 0,fun _ s => if s.val=0 then 1 else 3,fun _ _ => 3,fun _ _ => 0⟩ : Plan ⟨1,1,1,3⟩)) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel ((⟨1,1,1,3⟩ : Parameter))) (b := userModel ((⟨1,1,1,3⟩ : Parameter))) (⟨fun _ _ => 1,3,fun _ => 1,fun _ => 1⟩) ((⟨fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ _ _ => false,fun s (t : Fin 3) => if t.val=(if s.val=0 then 0 else 2) then 1 else 0,fun _ s => if s.val=0 then 1 else 3,fun _ _ => 3,fun _ _ => 0⟩ : Plan ⟨1,1,1,3⟩)) ?_ ?_ ?_ (h ((⟨1,1,1,3⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = ((⟨fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2)),fun _ _ _ => false,fun s (t : Fin 3) => if t.val=(if s.val=0 then 0 else 2) then 1 else 0,fun _ s => if s.val=0 then 1 else 3,fun _ _ => 3,fun _ _ => 0⟩ : Plan ⟨1,1,1,3⟩)) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, WholeReference.rooms, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | exact .unknown
def whole : Finding (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  onCoordinates




-- A kernel term, independent of any printed verdict.
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem effective : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) :=
  Pilot.Finding.proved whole rfl
#print axioms effective

example : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
