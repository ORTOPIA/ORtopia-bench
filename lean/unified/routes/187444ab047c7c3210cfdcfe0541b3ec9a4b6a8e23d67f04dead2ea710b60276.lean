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

namespace OrtopiaOpen
open Lean Meta Elab Tactic
private def expandSelected (target : Expr) (ids : List String) : MetaM Expr :=
  Meta.transform target (pre := fun e => do
    if let .const c _ := e.getAppFn then
      if let some user := privateToUserName? c then
        if ids.contains user.toString then
          if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
elab "ortopia_open " id:ident " [" ns:ident,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map fun i =>
    if i.getId.isAtomic then "WholeReference." ++ i.getId.toString else i.getId.toString
  let localId ← getFVarId id
  let typ ← inferType (mkFVar localId)
  let g ← (← getMainGoal).changeLocalDecl localId (← expandSelected typ names)
  let g ← g.withContext do g.change (← expandSelected (← g.getType) names)
  replaceMainGoal [g]
end OrtopiaOpen

theorem fullClaim : (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  intro p
  have tickOutside (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x)
      (f : WholeReference.F p) (j : WholeReference.Stage f) (t : ℤ)
      (h : ¬ (d.low f j ≤ t ∧ t ≤ d.high f j)) : x f j t = x f j (t-1) := by
    by_cases a : t < d.low f j
    · rw [(hx.1 f j t).1 a,(hx.1 f j (t-1)).1 (by omega)]
    rw [(hx.1 f j t).2 (by omega),(hx.1 f j (t-1)).2 (by omega)]
  have switched (b : Bool) : (((if b then 1 else 0 : ℤ)) : ℝ) =
      (if b then 1 else 0) := by cases b <;> simp
  have valueTransfer (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
      (hx : (gold p).feasible d x) : (gold p).value d x = (submitted p).value d x := by
    simp only [gold,WholeReference.model,submitted]
    ortopia_open hx [timeAt,change,tick,lastStage,bit]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_sum,switched]
    apply Finset.sum_congr rfl
    intro i _
    have window (j : WholeReference.Stage i) (t : ℤ) :
        (t:ℝ) * ((if x i j t then 1 else 0) - (if x i j (t-1) then 1 else 0)) =
        if d.low i j ≤ t ∧ t ≤ d.high i j then
          (t:ℝ) * ((if x i j t then 1 else 0) - (if x i j (t-1) then 1 else 0)) else 0 := by
      by_cases h : d.low i j ≤ t ∧ t ≤ d.high i j
      · rw [if_pos h]
      · rw [if_neg h,tickOutside d x hx i j t h,sub_self,mul_zero]
    simp only [← window] <;> rfl

  have bits (a b : Bool) :
      ((if a then (1:ℤ) else 0) ≤ if b then 1 else 0) ↔
       ((if a then (1:ℝ) else 0) ≤ if b then 1 else 0) := by cases a <;> cases b <;> norm_num
  have same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
      (gold p).feasible d x ↔ (submitted p).feasible d x := by
    have q : True := trivial
    dsimp only [gold,WholeReference.model,submitted]
    ortopia_open q [change,tick,lastStage,inWindow,bit]
    simp only [bits]
    constructor
    · rintro ⟨a,b,c,e,f,g,h⟩
      refine ⟨a,h,?_,?_,?_,f,?_⟩
      · intro j t
        have l := (Int.cast_le (R:=ℝ)).mpr (b j t)
        simpa only [Int.cast_sum, Int.cast_ite,Int.cast_sub,Int.cast_zero,Int.cast_natCast,switched,Int.cast_one] using l
      · intro j t
        have l := (Int.cast_le (R:=ℝ)).mpr (c j t)
        simpa only [Int.cast_sum, Int.cast_ite,Int.cast_sub,Int.cast_zero,Int.cast_natCast,switched,Int.cast_one] using l
      · intro j t
        have l := (Int.cast_le (R:=ℝ)).mpr (e j t)
        simpa only [Int.cast_sum, Int.cast_ite,Int.cast_sub,Int.cast_zero,Int.cast_natCast,switched,Int.cast_one] using l
      · intro u v j linked
        let t : ℤ := (j.val:ℤ)+1
        rcases lt_or_ge t (d.low v 0) with small|big
        · have z := (a v 0 t).1 small
          dsimp [t] at z
          rw [z]
          simp only [Bool.false_eq_true,ite_false]
          split <;> norm_num
        rcases le_or_gt t (d.high v 0) with within|late
        · exact g u v t linked ⟨big,within⟩
        have endWindow := hd.1 v 0
        have r := g u v (d.high v 0) linked ⟨endWindow.2.1,le_rfl⟩
        rw [(a v 0 _).2 le_rfl] at r
        have later (i : F p) (j : Stage i) (n : ℤ) :
            (if x i j n then (1:ℝ) else 0) ≤ (if x i j (n+1) then (1:ℝ) else 0) := by
          by_cases he : d.low i j ≤ n+1 ∧ n+1 ≤ d.high i j
          · simpa using h i j (n+1) he
          by_cases bef : n+1 < d.low i j
          · rw [(a i j _).1 (by omega),(a i j _).1 bef]
          · rw [(a i j _).2 (by omega),(a i j _).2 (by omega)]
        have up (i : F p) (j : Stage i) (n : ℤ) (k : ℕ) :
            (if x i j n then (1:ℝ) else 0) ≤ (if x i j (n+k) then (1:ℝ) else 0) := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.cast_succ,← add_assoc]
            exact le_trans ih (later _ _ _)
        have v' := up u (Fin.last _) (d.high v 0 - d.turnaround u) (t-d.high v 0).toNat
        rw [show d.high v 0 - d.turnaround u + ((t-d.high v 0).toNat:ℤ) = t-d.turnaround u by rw [Int.toNat_of_nonneg (sub_nonneg.mpr late.le)];ring] at v'
        rw [(a v 0 _).2 late.le]
        exact le_trans r v'
    · rintro ⟨a,h,b,c,e,f,g⟩
      refine ⟨a,?_,?_,?_,f,?_,h⟩
      · intro j t
        apply (Int.cast_le (R:=ℝ)).mp
        simpa only [Int.cast_sum,Int.cast_ite,Int.cast_sub,Int.cast_zero,Int.cast_natCast,switched,Int.cast_one] using b j t
      · intro j t
        apply (Int.cast_le (R:=ℝ)).mp
        simpa only [Int.cast_sum,Int.cast_ite,Int.cast_sub,Int.cast_zero,Int.cast_natCast,switched,Int.cast_one] using c j t
      · intro j t
        apply (Int.cast_le (R:=ℝ)).mp
        simpa only [Int.cast_sum,Int.cast_ite,Int.cast_sub,Int.cast_zero,Int.cast_natCast,switched,Int.cast_one] using e j t
      · rintro u v t linked ⟨lo,hi⟩
        have top := hd.1 v 0
        have cast : (((t-1).toNat):ℤ) = t-1 := Int.toNat_of_nonneg (by omega)
        let j : Fin p.horizon := ⟨(t-1).toNat,by omega⟩
        have r := g u v j linked
        rwa [show (j.val:ℤ) + 1 = t by dsimp [j];omega] at r
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(same d hd x).mp hx,rfl,(valueTransfer d hd x hx).symm⟩
  · intro d hd x hx
    have h := (same d hd x).mpr hx
    exact ⟨x,h,rfl,valueTransfer d hd x h⟩
end
#print axioms fullClaim


#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check fullClaim
