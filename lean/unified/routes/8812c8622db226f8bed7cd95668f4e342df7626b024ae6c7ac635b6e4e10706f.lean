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


private theorem droneOn (b : Bool) :
    ((if b then (1:ℝ) else 0) = 1) ↔ b = true := by cases b <;> simp

private theorem twoTerms (f : Fin 2 → ℝ) : (∑ j, f j) = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private theorem twoConfigs (a b c : Bool)
    (h : (if a then (1:ℝ) else 0) + (if b then 1 else 0) = (if c then 1 else 0)) :
    (if c then (1:ℝ) else 0) ≤ (if a then 1 else 0) + 2*(if b then 1 else 0) ∧
    (if a then (1:ℝ) else 0) + 2*(if b then 1 else 0) ≤ 2*(if c then 1 else 0) ∧
    (if a then (1:ℝ) else 0) + (if b then 1 else 0) ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num at h ⊢

private theorem droneFacet (u b z : ℝ) : u-b*(1-z) = b*(z-1)+u := by ring

private theorem droneOff (u b : ℝ) (h : 0 ≤ u) (hb : u ≤ b) :
    0 ≤ (0:ℝ) ∧ 0 ≤ u ∧ 0 ≤ b*0 ∧ b*(0-1)+u ≤ 0 := by
  simp only [mul_zero, zero_sub, mul_neg, mul_one]
  exact ⟨le_rfl,h,le_rfl,by linarith⟩


def onCoordinates : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  classical
  first
  | ortopia_try 50000 =>
    apply Finding.different
    intro h
    have bad := (h ((⟨1,2⟩ : Parameter))).1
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
        | ortopia_try 1620000 =>
          have agg (ha : gold6 p d x) (hm : gold7 p d x) (hz : gold33 p d x) (ht : gold34 p d x) :
              (gold10 p d x ∧ gold18 p d x ∧ gold19 p d x) ↔ (sub5 p d x ∧ sub11 p d x ∧ sub12 p d x) := by
            simp only [gold10, gold18, gold19, sub5, sub11, sub12, div_one, droneOn]
            apply and_congr
            · apply forall_congr'
              intro j
              apply iff_of_eq
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              cases he : d.eligible i j
              · simp [ha i j he]
              · simp
            apply and_congr
            · apply forall_congr'
              intro j
              apply iff_of_eq
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              cases he : d.eligible i j
              · simp [ha i j he, hm i j he]
              · simp only [ite_true, eq_self]; ring
            apply forall_congr'
            intro j
            apply iff_of_eq
            congr 1
            apply congrArg₂ (· + ·)
            · apply Finset.sum_congr rfl
              intro i _
              cases he : d.eligible i j
              · simp [ha i j he, hm i j he]
              · simp
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l _
            apply Finset.sum_congr rfl
            intro t _
            by_cases he : d.pair j l t = true
            · rw [if_pos he]; ring
            · simp [he, hz j l t he, ht j l t he]
          change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          have pos : gold3 p d := hd.2.2.2.1
          simp only [gold10, gold18, gold19, sub5, sub11, sub12, div_one, droneOn] at agg
          simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, WholeReference.model, and_self, true_and, and_true, graphIndicator01, div_one, twoTerms]
          simp only [droneOn, graphBitOff, droneFacet]
          constructor
          · rintro ⟨ha, hm, hw, ho, hc, _, _, _, conf, fleet, cv, bnd, firstL, secondL, comp,
              a1, a2, a3, a4, z1, z2, z3, z4, t1, t2, t3, t4, hz, ht, w1, w2, w3, w4, w5, nn, up⟩
            obtain ⟨ca, lf, ls⟩ := (agg ha hm hz ht).mp ⟨hc,firstL,secondL⟩
            have lim (j : J p) (m : Fin 2) : x.load j m ≤ d.upperLoad j m * (if x.opened j then 1 else 0) := by
              rw [mul_comm, ← div_le_iff (pos j m), ← conf j]
              exact up j m
            have raw (j : J p) (m : Fin 2) : x.load j m ≤ d.upperLoad j m := by
              have h := lim j m
              have hp := pos j m
              cases hb : x.opened j <;> simp [hb] at h <;> linarith
            have share (i : I p) (j : J p) (m : Fin 2) :
                0 ≤ x.share i j m ∧ x.share i j m ≤ x.load j m ∧
                x.share i j m ≤ d.upperLoad j m * (if x.assigned i j then 1 else 0) ∧
                d.upperLoad j m * ((if x.assigned i j then 1 else 0)-1)+x.load j m ≤ x.share i j m := by
              cases he : d.eligible i j
              · rw [hm i j he m, ha i j he]
                exact droneOff _ _ (nn j m) (raw j m)
              · exact ⟨a1 i j m he, a4 i j m he, a3 i j m he, a2 i j m he⟩
            refine ⟨conf, ?_, cv, bnd, fleet, ca, fun j => ⟨nn j 0, nn j 1, lim j 0, lim j 1, comp j⟩,
              fun i j => share i j 0, fun i j => share i j 1, ?_, ?_, lf, ls, ?_, ?_⟩
            · intro i j
              refine ⟨?_,ho i j⟩
              cases he : d.eligible i j
              · simp [ha i j he]
              · cases h : x.assigned i j <;> simp
            · intro j l t
              by_cases he : d.pair j l t = true
              · rw [if_pos he]
                refine ⟨z1 j l t he, (z3 j l t he).trans ?_, z3 j l t he, z4 j l t he, fun _ => z2 j l t he⟩
                cases h : x.assigned l j <;> simp
              · rw [hz j l t he, if_neg he]
                cases x.assigned l j <;> cases x.assigned t j <;> simp [he]
            · intro j l t
              by_cases he : d.pair j l t = true
              · exact ⟨t1 j l t he, t4 j l t he, t3 j l t he, t2 j l t he⟩
              · rw [hz j l t he, ht j l t he]
                exact droneOff _ _ (nn j 1) (raw j 1)
            · exact fun i j => ⟨fun he => ⟨w1 i j he,w4 i j he,w3 i j he,w2 i j he⟩, fun he => hw i j he 0⟩
            · intro i j
              cases he : d.eligible i j
              · rw [hw i j he 1,hm i j he 1]
              · exact w5 i j he
          · rintro ⟨conf,allo,cv,bnd,fleet,ca,lim,s1,s2,z,t,lf,ls,w,eqw⟩
            have ha : gold6 p d x := by
              intro i j he
              have h := (allo i j).1
              cases hh : x.assigned i j <;> norm_num [he,hh] at h ⊢
            have share (i : I p) (j : J p) (m : Fin 2) :
                0 ≤ x.share i j m ∧ x.share i j m ≤ x.load j m ∧
                x.share i j m ≤ d.upperLoad j m * (if x.assigned i j then 1 else 0) ∧
                d.upperLoad j m * ((if x.assigned i j then 1 else 0)-1)+x.load j m ≤ x.share i j m := by
              rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
              · exact s1 i j
              · exact s2 i j
            have hm : gold7 p d x := by
              intro i j he m
              apply le_antisymm _ (share i j m).1
              simpa [ha i j he] using (share i j m).2.2.1
            have hw : gold8 p d x := by
              intro i j he m
              rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
              · exact (w i j).2 he
              · exact (eqw i j).trans (hm i j he 1)
            have hz : gold33 p d x := by
              intro j l u he
              apply le_antisymm _ (z j l u).1
              simpa [he] using (z j l u).2.1
            have ht : gold34 p d x := by
              intro j l u he
              apply le_antisymm _ (t j l u).1
              simpa [hz j l u he] using (t j l u).2.2.1
            obtain ⟨hc,firstL,secondL⟩ := (agg ha hm hz ht).mpr ⟨ca,lf,ls⟩
            have cfg := fun j => twoConfigs _ _ _ (conf j)
            refine ⟨ha,hm,hw,fun i j => (allo i j).2,hc,fun j => (cfg j).1,fun j => (cfg j).2.1,
              fun j => (cfg j).2.2,conf,fleet,cv,bnd,firstL,secondL,fun j => (lim j).2.2.2.2,
              fun i j m _ => (share i j m).1, fun i j m _ => (share i j m).2.2.2,
              fun i j m _ => (share i j m).2.2.1, fun i j m _ => (share i j m).2.1,
              fun j l u _ => (z j l u).1, fun j l u he => (z j l u).2.2.2.2 he,
              fun j l u _ => (z j l u).2.2.1, fun j l u _ => (z j l u).2.2.2.1,
              fun j l u _ => (t j l u).1, fun j l u _ => (t j l u).2.2.2,
              fun j l u _ => (t j l u).2.2.1, fun j l u _ => (t j l u).2.1,hz,ht,
              fun i j he => ((w i j).1 he).1, fun i j he => ((w i j).1 he).2.2.2,
              fun i j he => ((w i j).1 he).2.2.1, fun i j he => ((w i j).1 he).2.1,
              fun i j _ => eqw i j, ?_, ?_⟩
            · intro j m
              rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
              · exact (lim j).1
              · exact (lim j).2.1
            · intro j m
              rw [conf j, div_le_iff (pos j m), mul_comm]
              rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
              · exact (lim j).2.2.1
              · exact (lim j).2.2.2.1
        | ortopia_try 180000 => (constructor <;> intro h <;> ortopia_from h)
        | ortopia_try 620000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, WholeReference.model, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 500000 =>
          simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, and_self, true_and, and_true, graphIndicator01, graphForallTrue, forall_and, ge_iff_le, gt_iff_lt]
          simp only [Finset.mul_sum, graphSelectCostFilter, graphSelectCost, graphBitLe, graphBitOff]
          constructor <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
          all_goals intros
          all_goals solve_by_elim
        | ortopia_try 80000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, WholeReference.model, and_self, true_and, and_true] <;> (constructor <;> intro h <;> ortopia_from h))
        | ortopia_try 200000 => (norm_num [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, WholeReference.model, and_self, true_and, and_true])
        | ortopia_try 12000 => (simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, and_self, true_and, and_true, and_assoc, and_comm, and_left_comm])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, actual_constraint, actual_objective, WholeReference.model, and_true, true_and, and_self] at hd ⊢
          constructor <;> revert hd <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
    · intro d x hd hx
      change _ = actual_objective p d x
      rw [cover_objective p d x]
      all_goals first
        | rfl
        | ortopia_try 550000 =>
          change (gradingModel p).feasible d x at hx
          rw [cover_constraint p d x] at hx
          have ha : gold6 p d x := hx.1
          have hw : gold8 p d x := hx.2.2.1
          simp only [actual_objective, sub15, gold42, WholeReference.model, and_self, true_and, and_true, droneOn, div_one, div_eq_mul_inv, mul_inv_rev, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          cases he : d.eligible i j
          · simp [ha i j he, hw i j he]
          · simp only [ite_true, eq_self]; ring
        | ortopia_try 620000 => (simp only [actual_objective, sub15, gold42, WholeReference.model, and_self, true_and, and_true, graphCell, graphForallCell, graphForallIndex, graphForallTrue, eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 80000 => (simp only [actual_objective, sub15, gold42, and_self, true_and, and_true])
        | ortopia_try 450000 => (simp only [actual_objective, sub15, gold42, and_self, true_and, and_true, graphIndicator01, ge_iff_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul] <;> (ring))
        | ortopia_try 200000 => (simp only [actual_objective, sub15, gold42, WholeReference.model, and_self, true_and, and_true] <;> (ring))
        | ortopia_try 200000 => (norm_num [actual_objective, sub15, gold42, WholeReference.model, and_self, true_and, and_true])
        | change (gradingModel p).accepts d at hd
          rw [cover_input p d] at hd
          change (gradingModel p).feasible d x at hx
          rw [cover_constraint p d x] at hx
          simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, actual_constraint, actual_objective, WholeReference.model, and_true, true_and, and_self] at hd hx ⊢
          revert hd hx
          simp only [and_imp]
          intros
          first | solve | simp_all | solve | linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel ((⟨1,2⟩ : Parameter))) (b := userModel ((⟨1,2⟩ : Parameter))) (⟨fun _ _ => true,fun _ _ _ => false,fun _ => 1/4,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,1,1/4,2,2,fun _ _ => 1,fun _ _ => 1⟩) ((⟨fun _ => true,fun _ (j : Fin 2) => decide (j.val=0),fun _ (m : Fin 2) => decide (m.val=0),fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ _ _ => 0,fun _ _ _ => 0⟩ : Plan ⟨1,2⟩)) ?_ ?_ ?_ (h ((⟨1,2⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = ((⟨fun _ => true,fun _ (j : Fin 2) => decide (j.val=0),fun _ (m : Fin 2) => decide (m.val=0),fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ _ _ => 0,fun _ _ _ => 0⟩ : Plan ⟨1,2⟩)) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)
        linarith
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel ((⟨1,2⟩ : Parameter))) (b := userModel ((⟨1,2⟩ : Parameter))) (⟨fun _ _ => true,fun _ _ _ => false,fun _ => 1/4,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,1,1/4,2,2,fun _ _ => 1,fun _ _ => 1⟩) ((⟨fun _ => true,fun _ (j : Fin 2) => decide (j.val=0),fun _ (m : Fin 2) => decide (m.val=0),fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ _ _ => 0,fun _ _ _ => 0⟩ : Plan ⟨1,2⟩)) ?_ ?_ ?_ (h ((⟨1,2⟩ : Parameter)))
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue]
    · rintro ⟨y,hy,hp,hv⟩
      try (change y = ((⟨fun _ => true,fun _ (j : Fin 2) => decide (j.val=0),fun _ (m : Fin 2) => decide (m.val=0),fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ => fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0,fun _ _ _ => 0,fun _ _ _ => 0⟩ : Plan ⟨1,2⟩)) at hp; subst y)
      first
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hv
      | solve | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy <;> norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
      | ortopia_try 180000 =>
        simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy hv
        revert hy
        simp only [and_imp]
        intros
        linarith
      | simp only [goldModel, userModel, submitted, actual_constraint, actual_objective, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, sub15, cover_input, cover_constraint, cover_objective, gold0, gold1, gold2, gold3, gold4, gold5, gold6, gold7, gold8, gold9, gold10, gold11, gold12, gold13, gold14, gold15, gold16, gold17, gold18, gold19, gold20, gold21, gold22, gold23, gold24, gold25, gold26, gold27, gold28, gold29, gold30, gold31, gold32, gold33, gold34, gold35, gold36, gold37, gold38, gold39, gold40, gold41, gold42, div_one, pow_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.isValue] at hy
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
