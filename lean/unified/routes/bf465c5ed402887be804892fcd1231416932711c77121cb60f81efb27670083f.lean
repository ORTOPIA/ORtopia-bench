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



def onCoordinates : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  classical
  first
  | ortopia_try 50000 =>
    apply Finding.different
    intro h
    have bad := (h ((⟨1,1,1,1⟩ : Parameter))).1
    contradiction
  | ortopia_try 2400000 =>
    apply Finding.equivalent
    intro p
    apply samePlan
    · rfl
    · intro d x hd
      change _ ↔ actual_constraint p d x
      rw [cover_constraint p d x]
      have edge (v : ℝ) (b : Bool) :
          ((v = 0 ∨ v = 1) ∧ (b = false → v = 0)) ↔
            ((v = 0 ∨ v = 1) ∧ v ≤ if b then 1 else 0) := by
        cases b <;> constructor <;> rintro ⟨rfl|rfl,h⟩ <;> norm_num at *
      have test (b : Bool) : ((if b then (1:ℝ) else 0) = 1) ↔ b = true := by
        cases b <;> simp
      have budget (e : sub0 p d x) : gold3 p d x ↔ sub2 p d x := by
        have cost (i) : (if d.candidate i then d.edgeCost i * x.buildEdge i else 0) =
            d.edgeCost i * x.buildEdge i := by
          cases h : d.candidate i
          · have off := ((edge _ _).mpr (e i)).2 h
            simp [off]
          · rfl
        simp only [gold3, edgeSpending, sub2, cost, iff_self]
      simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, true_and, and_true, and_self, edge, test]
      constructor
      · rintro ⟨eb,nb,flow,link,node,piece,q,nn,domain,e,v⟩
        refine ⟨e,v,(budget e).mp eb,nb,domain,flow,link,?_,nn,piece,q⟩
        rintro i j k o ⟨hj,hk | hk⟩
        · exact (node i o j k hj).1 hk
        · exact (node i o j k hj).2 hk
      · rintro ⟨e,v,eb,nb,domain,flow,link,node,nn,piece,q⟩
        exact ⟨(budget e).mpr eb,nb,flow,link,fun i o j k hj =>
          ⟨fun hk => node i j k o ⟨hj,.inl hk⟩,fun hk => node i j k o ⟨hj,.inr hk⟩⟩,
          piece,q,nn,domain,e,v⟩
    · intro d x hd hx
      change _ = actual_objective p d x
      rw [cover_objective p d x]
      rfl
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
        | ortopia_try 620000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 500000 =>
          simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, and_self, true_and, and_true, graphIndicator01, graphForallTrue, forall_and, ge_iff_le, gt_iff_lt]
          simp only [Finset.mul_sum, graphSelectCostFilter, graphSelectCost, graphBitLe, graphBitOff]
          constructor <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
          all_goals intros
          all_goals solve_by_elim
        | ortopia_try 80000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_self, true_and, and_true] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (norm_num [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_self, true_and, and_true])
        | ortopia_try 12000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, and_self, true_and, and_true, and_assoc, and_comm, and_left_comm])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, actual_constraint, actual_objective, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_true, true_and, and_self] at hd ⊢
          constructor <;> revert hd <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
    · intro d x hd hx
      change _ = actual_objective p d x
      rw [cover_objective p d x]
      all_goals first
        | rfl
        | ortopia_try 620000 => (simp only [actual_objective, sub11, gold14, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 80000 => (simp only [actual_objective, sub11, gold14, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_objective, sub11, gold14, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 200000 => (simp only [actual_objective, sub11, gold14, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_self, true_and, and_true] <;> (ring))
        | ortopia_try 200000 => (norm_num [actual_objective, sub11, gold14, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_self, true_and, and_true])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          change (gradingModel p).feasible d x at hx
          rw [cover_constraint p d x] at hx
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, actual_constraint, actual_objective, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, and_true, true_and, and_self] at hd hx ⊢
          revert hd hx
          simp only [and_imp]
          intros
          first | solve | simp_all | solve | linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel ((⟨1,1,1,1⟩ : Parameter))) (b := userModel ((⟨1,1,1,1⟩ : Parameter))) (⟨fun _ => true,fun _ _ => true, fun _ _ => false,fun _ => 1,fun _ => 1,fun _ => 1,1,1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,0,0,0⟩) (⟨fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩) ?_ ?_ ?_ (h ((⟨1,1,1,1⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = (⟨fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel ((⟨1,1,1,1⟩ : Parameter))) (b := userModel ((⟨1,1,1,1⟩ : Parameter))) (⟨fun _ => true,fun _ _ => true, fun _ _ => false,fun _ => 1,fun _ => 1,fun _ => 1,1,1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,0,0,0⟩) (⟨fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩) ?_ ?_ ?_ (h ((⟨1,1,1,1⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = (⟨fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, gradingModel, WholeReference.model, WholeReference.validGroups, WholeReference.orderedSlopes, WholeReference.validWeights, WholeReference.edgeSpending, WholeReference.nodeSpending, WholeReference.flowBalance, WholeReference.edgeLink, WholeReference.nodeLink, WholeReference.firstPiece, WholeReference.secondPiece, WholeReference.valueDomain, WholeReference.flowDomain, WholeReference.edgeDomain, WholeReference.nodeDomain, WholeReference.accessibility, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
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
