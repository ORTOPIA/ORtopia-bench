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


-- Both directions are needed for a network whose vertex type is a sum.
-- In particular, neither side of the sum is required to be inhabited.
private theorem graphSumNodes {α β : Type} (f : Sum α β → Prop) :
    (∀ x, f x) ↔ (∀ a, f (.inl a)) ∧ (∀ b, f (.inr b)) := by
  constructor
  · exact fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨l, r⟩ (a | b)
    · exact l a
    · exact r b

private theorem graphSumLeft {α β : Type} (a b : α) :
    ((Sum.inl a : Sum α β) = .inl b) ↔ a = b := by simp

private theorem graphSumRight {α β : Type} (a b : β) :
    ((Sum.inr a : Sum α β) = .inr b) ↔ a = b := by simp

private theorem graphSumLR {α β : Type} (a : α) (b : β) :
    Sum.inl a ≠ Sum.inr b := by simp

private theorem graphSumRL {α β : Type} (a : α) (b : β) :
    Sum.inr b ≠ Sum.inl a := by simp

private theorem graphBitOn (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 1) ↔ P := by
  by_cases p : P <;> simp [p]

private theorem graphMask (P : Prop) [Decidable P] (v : ℝ) :
    (if P then (1 : ℝ) else 0) * v = if P then v else 0 := by
  by_cases p : P <;> simp [p]

private theorem graphProduct (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) =
    if Q ∧ P then 1 else 0 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphProductDomain (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = 0 ∨
     (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = 1) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphProductBounds (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) ≤ (if Q then (1 : ℝ) else 0) ∧
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) ≤ (if P then (1 : ℝ) else 0) ∧
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) ≥
       (if Q then (1 : ℝ) else 0) + (if P then (1 : ℝ) else 0) - 1 := by
  by_cases p : P <;> by_cases q : Q <;> norm_num [p, q]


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



def onCoordinates : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  classical
  first
  | ortopia_try 50000 =>
    apply Finding.different
    intro h
    have bad := (h ((⟨0,1,0,0⟩ : Parameter))).1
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
        | ortopia_try 180000 => (constructor <;> intro h <;> ortopia_from h)
        | ortopia_try 700000 =>
          rw [← cover_constraint p d x]
          simp only [gradingModel, actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true, graphIndicator01, graphProductDomain, graphProductBounds, graphForallTrue]
          simp only [graphSumNodes, graphSumLeft, graphSumRight, graphSumLR, graphSumRL, Equiv.apply_eq_iff_eq,
            graphBitLe, graphBitOn, graphForallIndex, imp_and, forall_and, ge_iff_le,
            ite_false, Finset.sum_const_zero, sub_zero, sub_mul, graphMask, Finset.sum_sub_distrib, zero_sub]
          all_goals (constructor <;> intro h <;> ortopia_from h)
        | ortopia_try 620000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 500000 =>
          simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, and_self, true_and, and_true, graphIndicator01, graphForallTrue, forall_and, ge_iff_le, gt_iff_lt]
          simp only [Finset.mul_sum, graphSelectCostFilter, graphSelectCost, graphBitLe, graphBitOff]
          constructor <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
          all_goals intros
          all_goals solve_by_elim
        | ortopia_try 80000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (norm_num [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true])
        | ortopia_try 12000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold8, gold9, gold10, gold11, gold12, and_self, true_and, and_true, and_assoc, and_comm, and_left_comm])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, actual_constraint, actual_objective, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_true, true_and, and_self] at hd ⊢
          constructor <;> revert hd <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
    · intro d x hd hx
      change _ = actual_objective p d x
      rw [cover_objective p d x]
      all_goals first
        | rfl
        | ortopia_try 180000 =>
          simp only [actual_objective, sub11, gold13, and_self, true_and, and_true, graphProduct]
          all_goals simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        | ortopia_try 620000 => (simp only [actual_objective, sub11, gold13, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 80000 => (simp only [actual_objective, sub11, gold13, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_objective, sub11, gold13, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 200000 => (simp only [actual_objective, sub11, gold13, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true] <;> (ring))
        | ortopia_try 200000 => (norm_num [actual_objective, sub11, gold13, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_self, true_and, and_true])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          change (gradingModel p).feasible d x at hx
          rw [cover_constraint p d x] at hx
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, actual_constraint, actual_objective, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, and_true, true_and, and_self] at hd hx ⊢
          revert hd hx
          simp only [and_imp]
          intros
          first | solve | simp_all | solve | linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel ((⟨0,1,0,0⟩ : Parameter))) (b := userModel ((⟨0,1,0,0⟩ : Parameter))) (⟨Fin.elim0,Fin.elim0,Fin.elim0,1,fun _ _ => 0,0,1,1⟩) (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) ?_ ?_ ?_ (h ((⟨0,1,0,0⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel ((⟨0,1,0,0⟩ : Parameter))) (b := userModel ((⟨0,1,0,0⟩ : Parameter))) (⟨Fin.elim0,Fin.elim0,Fin.elim0,1,fun _ _ => 0,0,1,1⟩) (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) ?_ ?_ ?_ (h ((⟨0,1,0,0⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel ((⟨0,1,1,0⟩ : Parameter))) (b := userModel ((⟨0,1,1,0⟩ : Parameter))) (⟨Fin.elim0,Fin.elim0,Fin.elim0,1,fun _ _ => 0,0,1,1⟩) (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) ?_ ?_ ?_ (h ((⟨0,1,1,0⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel ((⟨0,1,1,0⟩ : Parameter))) (b := userModel ((⟨0,1,1,0⟩ : Parameter))) (⟨Fin.elim0,Fin.elim0,Fin.elim0,1,fun _ _ => 0,0,1,1⟩) (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) ?_ ?_ ?_ (h ((⟨0,1,1,0⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = (⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.objective, WholeReference.outgoing, WholeReference.incoming, WholeReference.bit, Function.Injective, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Bool.and_eq_true, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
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
