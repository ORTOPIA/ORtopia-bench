import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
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
-- import Mathlib.Tactic.SplitIfs
set_option maxHeartbeats 8000000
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
open WholeReference
open scoped BigOperators
theorem masked47 (p : GParam) (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (∀ i j k, d.arc i j = false → x.takes i j k = false ∧ x.loadSlack i j k = 0 ∧ x.timeSlack i j k = 0) ∧
    (∀ i j k, d.arc i (.inr j) = false → x.actualLink i j k = 0 ∧ x.perceivedLink i j k = 0) ∧
    (gold p).value d x = (submitted p).value d x := by
  have hx := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun i j k e => hx.1 i j k (Bool.eq_false_iff.mp e),fun i j k e => hx.2 i j k (Bool.eq_false_iff.mp e),?_⟩
  dsimp only [gold,WholeReference.model,submitted]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change d.cost i j k * (if x.takes i j k then (1 : ℝ) else 0) = _
  cases e : d.arc i j
  · have ht := (hx.1 i j k (Bool.eq_false_iff.mp e)).1
    simp [ht]
  · simp

private theorem demand47 (p : GParam) (d : GInput p) (j : N p) :
    (∑ r, if j = Sum.inr (r,false) ∨ j = Sum.inr (r,true) then d.people r else 0) =
      (match j with | .inl _ => (0 : ℝ) | .inr a => d.people a.1) := by
  rcases j with z|⟨i,b⟩
  · simp
  · cases b <;> simp [eq_comm]
theorem effective (p : GParam) (d : GInput p) (x : GPlan p)
    (hd : (gold p).accepts d) (hx : (submitted p).feasible d x) :
    (gold p).feasible d x ∧ (gold p).observe d x = (submitted p).observe d x ∧
    (gold p).value d x = (submitted p).value d x := by
  obtain ⟨off,link,pay⟩ := masked47 p d x hx
  have gate (i j : N p) (k : K p) :
      (if d.arc i j = true ∧ x.takes i j k = true then (1 : ℝ) else 0) =
      (if x.takes i j k then (1 : ℝ) else 0) := by
    cases e : d.arc i j
    · simp [(off i j k e).1]
    · simp
  simp only [submitted,gate] at hx
  obtain ⟨rank,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,
    f28,f29,f30,f31,f32,f33,f34,f35,f36,f37,_,_⟩ := hx
  have vehicle (r : I p) : Nonempty (K p) := by
    by_contra e
    haveI : IsEmpty (Fin p.vehicles) := ⟨fun k => e ⟨k⟩⟩
    have h := f9 (r,false)
    simp at h
  have legs := hd.2.2.2.1
  refine ⟨⟨⟨f9,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,off,link⟩,rfl,pay⟩
  · intro k
    exact ⟨(f13 k).1,(f13 k).2,(f11 k).1,(f12 k).1,(f11 k).2,(f12 k).2,fun c => (f10 k c).symm⟩
  · intro c k
    have low := f16 k c
    have high := f17 k c
    have flip (a : ℝ) : max a 0 = max 0 a := max_comm _ _
    simp only [flip] at low high
    exact ⟨low,high⟩
  · intro r k
    refine ⟨?_,f18 k r,(f25 k r).2.2,(f25 k r).2.1⟩
    apply (f19 k r).trans
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro j _
      symm
      split
      · rfl
      · next hn =>
        have no : d.arc (.inr (r,false)) j = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases (legs _ _ h).2 with v|v
          · exact hn v.2
          · exact Bool.false_ne_true v.1
        simp [(off _ _ k no).1]
    · apply Finset.sum_congr rfl
      intro j _
      symm
      split
      · rfl
      · next hn =>
        have no : d.arc (.inr (r,true)) j = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases (legs _ _ h).2 with v|v
          · exact Bool.false_ne_true v.1
          · exact hn v.2
        simp [(off _ _ k no).1]
  · intro k
    exact ⟨(f20 k).1,(f20 k).2,(f21 k).1,(f21 k).2,(f23 k).1,le_trans (f23 k).1 (f23 k).2,(f23 k).2,
      f22 k,f24 k,f26 k⟩
  · intro i k
    have z := f30 k i
    have lo := max_le_iff.mp z.1
    have hi := le_min_iff.mp z.2
    have tm := max_le_iff.mp (f14 k i).1.1
    exact ⟨(f27 k i).1,(f27 k i).2,lo.2,lo.1,hi.1,hi.2,(f31 k i).2,(f31 k i).1,tm.2,tm.1,
      (f14 k i).1.2,(f14 k i).2⟩
  · intro k
    refine ⟨(f28 k).1,(f28 k).2,f33 k,?_⟩
    rw [← add_sub_assoc]
    exact f34 k
  · intro i j k h
    obtain ⟨load,bound⟩ := f29 k i j h
    obtain ⟨eq,v⟩ := f32 k i j h
    refine ⟨f15 k i j h,abs_le.mp bound,?_,?_,abs_le.mp v,?_⟩
    · intro first
      have hfirst : i = Sum.inl 0 ∨ ∃ r, i = Sum.inr (r,false) := by
        rcases i with z|⟨i,flg⟩
        · left; exact congrArg Sum.inl ((beq_iff_eq z (0:Fin 4)).mp first)
        · right; cases flg
          · exact ⟨i,rfl⟩
          · exact False.elim (Bool.false_ne_true first)
      rw [if_pos hfirst,demand47] at load
      cases j <;> exact load
    · intro second
      have hs : ¬ (i = Sum.inl 0 ∨ ∃ r, i = Sum.inr (r,false)) := by
        rintro (rfl|⟨r,rfl⟩) <;> exact Bool.false_ne_true second
      rw [if_neg hs,demand47,← sub_eq_add_neg] at load
      cases j <;> exact load
    · rw [mul_sub,mul_one] at eq
      linarith only [eq]
  · intro r
    obtain ⟨k⟩ := vehicle r
    exact ⟨(f25 k r).1,(f37 r).1.1,(f37 r).1.2,(f37 r).2⟩
  · intro j
    obtain ⟨k⟩ := vehicle j.1
    refine ⟨(f35 k (.inl 0) j).1,(f36 k (.inl 0) j).1,?_⟩
    intro i a e
    have u := (f35 a i j).2 e
    have v := (f36 a i j).2 e
    exact ⟨abs_le.mp u.2,abs_le.mp v.2,u.1,v.1⟩


def OrderedPath (p : GParam) (d : GInput p) (x : GPlan p) : Prop :=
  ∃ f : N p → K p → ℝ, ∀ i j k, d.arc i j = true → x.takes i j k = true → f i k < f j k
theorem reverse47 (p : GParam) (d : GInput p) (x : GPlan p)
    (hd : (gold p).accepts d) (hx : (gold p).feasible d x) (ho : OrderedPath p d x) :
    (submitted p).feasible d x := by
  obtain ⟨flow,ex,ld,off,link⟩ := hx
  have gate (i j : N p) (k : K p) :
      (if d.arc i j = true ∧ x.takes i j k = true then (1 : ℝ) else 0) =
      (if x.takes i j k then (1 : ℝ) else 0) := by
    cases e : d.arc i j
    · simp [(off i j k e).1]
    · simp
  have legs := hd.2.2.2.1
  have flip (a : ℝ) : max a 0 = max 0 a := max_comm _ _
  simp only [submitted,gate] 
  refine ⟨?_,flow.1,fun k i => ((flow.2.1 k).2.2.2.2.2.2 i).symm,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨w,hw⟩ := ho
    let L (i : N p) (k : K p) := Finset.univ.filter (fun j => w j k < w i k)
    have bound (i : N p) (k : K p) : ((L i k).card:ℝ) ≤ 2*(p.requests:ℝ)+4-1 := by
      have h : L i k ⊂ Finset.univ := by
        refine ⟨Finset.subset_univ _,fun v => ?_⟩
        exact (lt_irrefl _) (Finset.mem_filter.mp (v (Finset.mem_univ i))).2
      have h1 := Finset.card_lt_card h
      simp only [Finset.card_univ,N,C,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h1
      have hh : (L i k).card + 1 ≤ 2*p.requests+4 := by omega
      have zz : ((L i k).card:ℝ)+1 ≤ 2*(p.requests:ℝ)+4 := by exact_mod_cast hh
      linarith
    refine ⟨fun i k => (L i k).card,fun k i => ⟨⟨Nat.cast_nonneg _,bound i k⟩,?_⟩⟩
    intro j e
    cases b : x.takes i j k
    · simp only [Bool.false_eq_true,ite_false,sub_zero,mul_one]
      linarith [bound i k, Nat.cast_nonneg (α:=ℝ) (L j k).card]
    · have lt := hw i j k e b
      have sub : L i k ⊂ L j k := by
        constructor
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hz).2 lt⟩
        · intro e
          exact (lt_irrefl _) (Finset.mem_filter.mp (e (Finset.mem_filter.mpr ⟨Finset.mem_univ i,lt⟩))).2
      have h : (L i k).card+1 ≤ (L j k).card := Finset.card_lt_card sub
      simp only [ite_true,sub_self,mul_zero,sub_zero,ge_iff_le]
      exact_mod_cast h
  · exact fun k => ⟨(flow.2.1 k).2.2.1,(flow.2.1 k).2.2.2.2.1⟩
  · exact fun k => ⟨(flow.2.1 k).2.2.2.1,(flow.2.1 k).2.2.2.2.2.1⟩
  · exact fun k => ⟨(flow.2.1 k).1,(flow.2.1 k).2.1⟩
  · intro k i
    obtain ⟨_,_,_,_,_,_,_,_,a,b,c,d⟩ := ld.1 i k
    exact ⟨⟨max_le b a,c⟩,d⟩
  · exact fun k i j e => (ld.2.2.1 i j k e).1
  · intro k i
    simp only [flip]
    exact (flow.2.2 i k).1
  · intro k i
    simp only [flip]
    exact (flow.2.2 i k).2
  · exact fun k r => (ex.1 r k).2.1
  · intro k r
    apply (ex.1 r k).1.trans
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro j _
      split
      · rfl
      · next hn =>
        have no : d.arc (.inr (r,false)) j = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases (legs _ _ h).2 with v|v
          · exact hn v.2
          · exact Bool.false_ne_true v.1
        simp [(off _ _ k no).1]
    · apply Finset.sum_congr rfl
      intro j _
      split
      · rfl
      · next hn =>
        have no : d.arc (.inr (r,true)) j = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases (legs _ _ h).2 with v|v
          · exact Bool.false_ne_true v.1
          · exact hn v.2
        simp [(off _ _ k no).1]
  · exact fun k => ⟨(ex.2 k).1,(ex.2 k).2.1⟩
  · exact fun k => ⟨(ex.2 k).2.2.1,(ex.2 k).2.2.2.1⟩
  · exact fun k => (ex.2 k).2.2.2.2.2.2.2.1
  · exact fun k => ⟨(ex.2 k).2.2.2.2.1,(ex.2 k).2.2.2.2.2.2.1⟩
  · exact fun k => (ex.2 k).2.2.2.2.2.2.2.2.1
  · exact fun k r => ⟨(ld.2.2.2.1 r).1,(ex.1 r k).2.2.2,(ex.1 r k).2.2.1⟩
  · exact fun k => (ex.2 k).2.2.2.2.2.2.2.2.2
  · exact fun k i => ⟨(ld.1 i k).1,(ld.1 i k).2.1⟩
  · exact fun k => ⟨(ld.2.1 k).1,(ld.2.1 k).2.1⟩
  · intro k i j e
    obtain ⟨_,b,g,h,_⟩ := ld.2.2.1 i j k e
    refine ⟨?_,abs_le.mpr b⟩
    split
    · next a =>
      have r := g (by rcases a with rfl|⟨r,rfl⟩ <;> rfl)
      rw [demand47]
      cases j <;> exact r
    · next a =>
      have r := h (by
        rcases (legs _ _ e).2 with v|v
        · exfalso
          apply a
          rcases i with z|⟨i,flg⟩
          · left; exact congrArg Sum.inl ((beq_iff_eq z (0:Fin 4)).mp v.1)
          · right; cases flg
            · exact ⟨i,rfl⟩
            · exact False.elim (Bool.false_ne_true v.1)
        · exact v.1)
      rw [demand47,← sub_eq_add_neg]
      cases j <;> exact r
  · intro k i
    obtain ⟨_,_,a,b,c,e,_⟩ := ld.1 i k
    exact ⟨max_le b a,le_min c e⟩
  · intro k i
    obtain ⟨_,_,_,_,_,_,a,b,_⟩ := ld.1 i k
    exact ⟨b,a⟩
  · intro k i j e
    obtain ⟨_,_,_,_,v,h⟩ := ld.2.2.1 i j k e
    refine ⟨?_,abs_le.mpr v⟩
    rw [mul_sub,mul_one]
    linarith only [h]
  · exact fun k => (ld.2.1 k).2.2.1
  · intro k
    rw [add_sub_assoc]
    exact (ld.2.1 k).2.2.2
  · exact fun k i j => ⟨(ld.2.2.2.2 j).1, fun e => ⟨((ld.2.2.2.2 j).2.2 i k e).2.2.1,
      abs_le.mpr ((ld.2.2.2.2 j).2.2 i k e).1⟩⟩
  · exact fun k i j => ⟨(ld.2.2.2.2 j).2.1,fun e => ⟨((ld.2.2.2.2 j).2.2 i k e).2.2.2,
      abs_le.mpr ((ld.2.2.2.2 j).2.2 i k e).2.1⟩⟩
  · exact fun r => ⟨⟨(ld.2.2.2.1 r).2.1,(ld.2.2.2.1 r).2.2.1⟩,(ld.2.2.2.1 r).2.2.2⟩
  · exact fun i j k v => off i j k (Bool.eq_false_iff.mpr v)
  · exact fun i j k v => link i j k (Bool.eq_false_iff.mpr v)
theorem fullClaim (p : GParam) (d : GInput p) (hd : (gold p).accepts d)
    (x : GPlan p) :
    (submitted p).feasible d x ↔ (gold p).feasible d x ∧ OrderedPath p d x := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h.1
    refine ⟨(effective _ _ _ hd h).1,w,?_⟩
    intro i j k e a
    have z := (hw k i).2 j e
    simp only [e,a,and_self,ite_true,sub_self,mul_zero,sub_zero] at z
    exact lt_of_lt_of_le (lt_add_one _) z
  · exact fun h => reverse47 _ _ _ hd h.1 h.2
theorem positiveTimes (p : GParam) (d : GInput p) (hd : (gold p).accepts d)
    (ht : ∀ i j, d.arc i j = true → 0 < d.time i j) :
    ∀ plan value, PlanGraph.Reachable (gold p) d plan value ↔ PlanGraph.Reachable (submitted p) d plan value := by
  intro plan value
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    have path : OrderedPath p d x := by
      refine ⟨x.actual,?_⟩
      intro i j k arc used
      have h := (hx.2.2.1.2.2.1 i j k arc).1
      change x.actual i k + d.time i j - d.bigM * (1 - (if x.takes i j k then 1 else 0)) ≤ x.actual j k at h
      simp only [used, ite_true,sub_self,mul_zero,sub_zero] at h
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (ht _ _ arc)) h
    have g := reverse47 _ _ _ hd hx path
    exact ⟨x,g,hp,(masked47 p d x g).2.2.symm.trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    obtain ⟨h,s,t⟩ := effective p d x hd hx
    exact ⟨x,h,s.trans hp,t.trans hv⟩

theorem positivePassengers (p : GParam) (d : GInput p) (hd : (gold p).accepts d)
    (num : ∀ r, 0 < d.people r) :
    ∀ plan value, PlanGraph.Reachable (gold p) d plan value ↔ PlanGraph.Reachable (submitted p) d plan value := by
  intro plan value
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    have path : OrderedPath p d x := by
      let order : N p → K p → ℝ := fun i k => match i with
        | .inl z => if z=0 ∨ z=2 then -(d.cap k)-1 else d.cap k+1
        | .inr (_,b) => if b then -(x.load i k) else x.load i k
      have inside (c : C p) (k : K p) : -(d.cap k)-1 < order (.inr c) k ∧ order (.inr c) k < d.cap k+1 := by
        have a := (hx.2.2.1.1 (.inr c) k).1
        have b := (hx.2.2.1.1 (.inr c) k).2.1
        simp only [order]
        split <;> constructor <;> linarith only [a,b]
      refine ⟨order,?_⟩
      intro i j k arc used
      have flow := hx.2.2.1.2.2.1 i j k arc
      have v := flow.2.1
      change -(d.bigM * (1-(if x.takes i j k then 1 else 0))) ≤ x.loadSlack i j k ∧
          x.loadSlack i j k ≤ d.bigM * (1-(if x.takes i j k then 1 else 0)) at v
      simp only [used,ite_true,sub_self,mul_zero,neg_zero] at v
      have noSlack := le_antisymm v.2 v.1
      rcases (hd.2.2.2.1 i j arc).2 with ⟨hi,hj⟩|⟨hi,hj⟩
      · have rise := flow.2.2.1 hi
        rw [noSlack,add_zero] at rise
        rcases i with z|⟨u,a⟩
        · have e : z=0 := (beq_iff_eq _ _).mp hi
          subst z
          rcases j with l|c
          · have e : l=1 := (beq_iff_eq _ _).mp hj
            subst l
            exact (Bool.false_ne_true (hd.2.2.2.2.1.symm.trans arc)).elim
          · exact (inside c k).1
        · cases a
          · rcases j with l|⟨r,b⟩
            · have e : l=1 := (beq_iff_eq _ _).mp hj
              subst l
              exact (inside (u,false) k).2
            · cases b
              · change x.load _ k < x.load _ k
                rw [rise]
                exact lt_add_of_pos_right _ (num r)
              · exact (Bool.false_ne_true hj).elim
          · exact (Bool.false_ne_true hi).elim
      · have fall := flow.2.2.2.1 hi
        rw [noSlack,add_zero] at fall
        rcases i with z|⟨u,a⟩
        · have e : z=2 := (beq_iff_eq _ _).mp hi
          subst z
          rcases j with l|c
          · have e : l=3 := (beq_iff_eq _ _).mp hj
            subst l
            exact (Bool.false_ne_true (hd.2.2.2.2.2.symm.trans arc)).elim
          · exact (inside c k).1
        · cases a
          · exact (Bool.false_ne_true hi).elim
          · rcases j with l|⟨r,b⟩
            · have e : l=3 := (beq_iff_eq _ _).mp hj
              subst l
              exact (inside (u,true) k).2
            · cases b
              · exact (Bool.false_ne_true hj).elim
              · change -x.load (.inr (u,true)) k < -x.load (.inr (r,true)) k
                rw [fall]
                exact neg_lt_neg (sub_lt_self _ (num r))
    have g := reverse47 _ _ _ hd hx path
    exact ⟨x,g,hp,(masked47 p d x g).2.2.symm.trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    obtain ⟨h,s,t⟩ := effective p d x hd hx
    exact ⟨x,h,s.trans hp,t.trans hv⟩

namespace Boundary47
abbrev p : GParam := ⟨3,1⟩
abbrev node := N p
abbrev c (j : Fin 3) (b : Bool) : node := .inr (j,b)
def arc (a b : node) : Bool := decide (
  (a = .inl 0 ∧ b = c 0 false) ∨ (a = c 0 false ∧ b = .inl 1) ∨
  (a = .inl 2 ∧ b = c 0 true) ∨ (a = c 0 true ∧ b = .inl 3) ∨
  (a = c 1 false ∧ b = c 2 false) ∨ (a = c 2 false ∧ b = c 1 false) ∨
  (a = c 1 true ∧ b = c 2 true) ∨ (a = c 2 true ∧ b = c 1 true))
def d : GInput p := ⟨arc,fun _ _ => 0,fun _ _ _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,
  fun _ => 1,1,0,0,0,0,10⟩
def x : GPlan p := {
  takes := fun i j _ => arc i j
  unload := fun _ _ => false
  reload := fun _ _ => false
  anyUnload := fun _ => false
  anyReload := fun _ => false
  actual := fun _ _ => 0
  perceived := fun _ _ => 0
  load := fun _ _ => 0
  doneUnloading := fun _ => 0
  ready := fun _ => 0
  available := fun _ => 0
  ride := fun _ => 0
  unifiedActual := fun _ => 0
  unifiedPerceived := fun _ => 0
  loadSlack := fun _ _ _ => 0
  timeSlack := fun _ _ _ => 0
  actualLink := fun _ _ _ => 0
  perceivedLink := fun _ _ _ => 0
  excess := fun _ _ => 0
  side := fun _ _ => false
  factor := fun _ _ => 1 }
theorem valid : (gold p).accepts d := by
  refine ⟨by norm_num [d], fun _ => le_rfl, fun _ => zero_le_one,?_,rfl,rfl⟩
  intro i j h
  change arc i j = true at h
  simp only [arc,decide_eq_true_eq] at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
theorem loop : (gold p).feasible d x := by
  have mask (u : Bool) : 0 ≤ (10 : ℝ)*(1-(if u then 1 else 0)) := by cases u <;> norm_num
  have negmask (u : Bool) : -((10 : ℝ)*(1-(if u then 1 else 0))) ≤ 0 := neg_nonpos.mpr (mask u)
  have h : True := trivial
  dsimp only [gold,WholeReference.model]
  ortopia_open h [flows,exchange,loadAndTime,leftEnd,delivered,route,sends,receives,picked,pick,dropOff,bit,symmetricBound,demand]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [x,d,p,Fin.sum_univ_one]
    decide
  · simp [x,d,p,← ite_and,sub_eq_zero] 
    intro r
    symm
    apply sub_eq_zero.mpr
    norm_cast
    revert r
    decide
  · have demand (j : node) : (match j with | .inl _ => (0:ℝ) | .inr _ => 0) = 0 := by cases j <;> rfl
    simp [x,d,mask,negmask,demand] <;> try norm_num
  · simp [x,d]
  · simp [x,d]
theorem noOrder : ¬ OrderedPath p d x := by
  rintro ⟨f,h⟩
  exact lt_asymm (h (c 1 false) (c 2 false) 0 (by decide) (by decide)) (h _ _ _ (by decide) (by decide))
theorem zeroCase : ¬ PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x valid loop
  rintro ⟨y,hy,eq,_⟩
  change y=x at eq
  subst y
  exact noOrder ((fullClaim _ _ valid x).mp hy).2
end Boundary47
-- A disconnected cycle of empty jobs is not a passenger trip.
def trip (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧
    ∀ (k : K p) (a : N p),¬Relation.TransGen (fun i j => d.arc i j=true ∧ x.takes i j k=true) a a}
theorem routeCharacterization (p : GParam) (d : GInput p) (x : GPlan p) :
    OrderedPath p d x ↔
    ∀ (k : K p) (a : N p),¬Relation.TransGen (fun i j => d.arc i j=true ∧ x.takes i j k=true) a a := by
  let R := fun (k : K p) i j => d.arc i j=true ∧ x.takes i j k=true
  constructor
  · rintro ⟨f,h⟩ k a
    have step {i j} (e : Relation.TransGen (R k) i j) : f i k < f j k := by
      induction e with
      | single t => exact h _ _ k t.1 t.2
      | tail _ u ih => exact ih.trans (h _ _ k u.1 u.2)
    exact fun e => (lt_irrefl _) (step e)
  · intro h
    let predecessors := fun i k => Finset.univ.filter fun a => Relation.TransGen (R k) a i
    refine ⟨fun i k => ((predecessors i k).card : ℝ),?_⟩
    intro i j k a b
    have sub : predecessors i k ⊂ predecessors j k := by
      constructor
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2.tail ⟨a,b⟩⟩
      · intro inc
        have w : i ∈ predecessors j k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.single ⟨a,b⟩⟩
        exact h k i (Finset.mem_filter.mp (inc w)).2
    exact (Nat.cast_lt (α:=ℝ)).mpr (Finset.card_lt_card sub)
theorem actualRoutes (p : GParam) : PlanGraph.Equivalent (trip p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have q := reverse47 p d x hd h.1 ((routeCharacterization p d x).mpr h.2)
    exact ⟨x,q,rfl,(masked47 p d x q).2.2.symm⟩
  · intro d hd x h
    have t := (fullClaim p d hd x).mp h
    exact ⟨x,⟨t.1,(routeCharacterization p d x).mp t.2⟩,rfl,(masked47 p d x h).2.2⟩
end
#print axioms positivePassengers
#print axioms positiveTimes
#print axioms fullClaim
#print axioms Boundary47.zeroCase




#print axioms routeCharacterization
#print axioms actualRoutes

#check positivePassengers
#check positiveTimes
#check fullClaim
#check Boundary47.zeroCase
#check routeCharacterization
#check actualRoutes
