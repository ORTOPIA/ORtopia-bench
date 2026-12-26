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
namespace Network
set_option maxHeartbeats 4800000
variable {p : GParam} (d : GInput p) (x : GPlan p) (l : Line)
def hit (a : Arc) (t : Minute) : ℝ := if x.useArc l a t then 1 else 0
def endAt (a : Arc) (t : Minute) : ℝ :=
  ∑ s : Minute, if s.val + duration d l a = t.val then hit x l a s else 0
theorem byArc (q : Arc → Minute → Prop) [∀ a t, Decidable (q a t)] :
    (WholeReference.count x l q : ℝ) =
    ∑ a, ∑ t, if q a t then hit x l a t else 0 := by
  simp only [WholeReference.count,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : q a t <;> cases e : x.useArc l a t <;> simp [h,e,hit]
theorem twelve (f : Arc → ℝ) :
    ∑ a, f a = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  <;> rfl
theorem outgoing (n : Station) (t : Minute) :
    (WholeReference.count x l (fun a u => origin a=n.val ∧ u=t) : ℝ) =
      ∑ a, if origin a=n.val then hit x l a t else 0 := by
  rw [byArc]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : origin a=n.val <;> simp [e]
theorem incoming (n : Station) (t : Minute) :
    (WholeReference.count x l (fun a u => dest a=n.val ∧ u.val+duration d l a=t.val) : ℝ) =
      ∑ a, if dest a=n.val then endAt d x l a t else 0 := by
  rw [byArc]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : dest a=n.val <;> simp [e,endAt]
def balance (n : Station) (t : Minute) :=
  WholeReference.count x l (fun a u => origin a=n.val ∧ u=t) =
    WholeReference.count x l (fun a u => dest a=n.val ∧ u.val+duration d l a=t.val)
theorem four (t : Minute) : (∀ n, balance d x l n t) ↔
    hit x l 0 t + hit x l 4 t = endAt d x l 0 t + endAt d x l 7 t + endAt d x l 8 t ∧
    hit x l 1 t + hit x l 6 t + hit x l 11 t = endAt d x l 1 t + endAt d x l 4 t ∧
    hit x l 2 t + hit x l 5 t = endAt d x l 2 t + endAt d x l 6 t + endAt d x l 9 t ∧
    hit x l 3 t + hit x l 7 t + hit x l 10 t = endAt d x l 3 t + endAt d x l 5 t := by
  have all (P : Station → Prop) : (∀ n, P n) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    simp only [Fin.forall_fin_succ,IsEmpty.forall_iff,and_true]
    <;> rfl
  have cv (n : Station) : balance d x l n t ↔
      (∑ a, if origin a=n.val then hit x l a t else 0) =
      ∑ a, if dest a=n.val then endAt d x l a t else 0 := by
    rw [← outgoing, ← incoming,Nat.cast_inj]
    rfl
  rw [all]
  simp only [cv,twelve]
  norm_num [origin,dest,show (3:Arc).val = 3 from rfl,show (3:Station).val=3 from rfl]
def pairArc (i : Direction) (a b : Arc) := if i.val=0 then a else b
theorem select (q : Arc → Minute → Prop) [∀ a t,Decidable (q a t)] (a : Arc) :
    (WholeReference.count x l (fun b t => b.val=a.val ∧ q b t) : ℝ) =
      ∑ t, if q a t then hit x l a t else 0 := by
  rw [byArc,Finset.sum_eq_single a]
  · simp
  · intro b _ ne
    have h : b.val ≠ a.val := fun e => ne (Fin.ext e)
    simp [h]
  · simp
theorem chosen (i : Direction) (a b : Arc) (t : Minute) :
    hit x l (pairArc i a b) t = if i.val=0 then hit x l a t else hit x l b t := by
  unfold pairArc
  split <;> rfl
theorem outCount (k : Depot) (t : ℕ) :
    (departed x k l t : ℝ) = ∑ s : Minute, if s.val ≤ t then
      (if k.val=0 then hit x l 8 s else hit x l 9 s) else 0 := by
  have e : 8+k.val = (pairArc k 8 9).val := by
    unfold pairArc;split <;> norm_num <;> omega
  unfold departed
  simp only [e,← chosen]
  exact select x l (fun _ s => s.val ≤ t) _
theorem inCount (k : Depot) (t : ℕ) :
    (returned d x k l t : ℝ) = ∑ s : Minute, if s.val+d.deadhead l ≤ t then
      (if k.val=0 then hit x l 10 s else hit x l 11 s) else 0 := by
  have e : 10+k.val = (pairArc k 10 11).val := by
    unfold pairArc;split <;> norm_num <;> omega
  have f : duration d l (pairArc k 10 11) = d.deadhead l := by
    unfold pairArc;split <;> rfl
  unfold returned
  simp only [e,← chosen]
  rw [select x l (fun a s => s.val+duration d l a ≤ t) _,f]
theorem runCode (i : Direction) : 4+i.val = (pairArc i 4 5).val := by
  unfold pairArc;split <;> norm_num <;> omega
theorem periodCount (i : Direction) (q : Minute → Prop) [DecidablePred q] :
    (WholeReference.count x l (fun b s => b.val=4+i.val ∧ q s) : ℝ) =
    ∑ s, if q s then (if i.val=0 then hit x l 4 s else hit x l 5 s) else 0 := by
  simp only [runCode,← chosen]
  exact select x l (fun _ s => q s) _
def window (t : Minute) (n : ℕ) :=
   t.val ≤ n ∧ (60:ℝ)*n < 60*t.val+d.headwaySeconds l
instance timeDec (t : Minute) (n : ℕ) : Decidable (window d l t n) := by unfold window;infer_instance
theorem round (t : Minute) (n : ℕ) (hi : n < 481) :
    (t.val ≤ n ∧ n < 481 ∧ (60:ℝ)*n < 60*t.val+d.headwaySeconds l) ↔ window d l t n := by
  simp [window,hi]
theorem safe (legal : ∀ a t, x.useArc l a t = true → legalArc d l a t)
    (i : Direction) (t : Minute) :
    headway d x l i t ↔
    (∑ s : Minute, if window d l t s.val then
      (if i.val=0 then hit x l 4 s else hit x l 5 s) else 0) ≤ 1 ∧
    (∑ s : Minute, if window d l t (s.val+d.running l) then
      (if i.val=0 then hit x l 4 s else hit x l 5 s) else 0) ≤ 1 := by
  have cv (z : ℕ) : z ≤ 1 ↔ (z:ℝ) ≤ 1 := by norm_cast
  let a := pairArc i 4 5
  have f : duration d l a = d.running l := by
    dsimp only [a,pairArc];split <;> rfl
  unfold headway
  dsimp only
  rw [cv,cv,periodCount x l i (fun s => t.val ≤ s.val ∧ s.val < 481 ∧ (60:ℝ)*(s.val : ℕ) < 60*t.val + d.headwaySeconds l)]
  simp only [round d l t _ (Fin.isLt _),← chosen,runCode]
  have ar := select x l (fun b s => t.val ≤ s.val+duration d l b ∧
    s.val+duration d l b < 481 ∧ (60:ℝ)*(s.val+duration d l b : ℕ) < 60*t.val + d.headwaySeconds l) a
  rw [ar]
  apply and_congr_right
  intro _
  apply iff_of_eq
  exact congrArg (fun z : ℝ => z ≤ 1) (by
    apply Finset.sum_congr rfl
    intro s _
    rw [f]
    cases h : x.useArc l a s
    · change _ = if _ then hit x l a s else _
      simp [hit,h]
    · have u := (legal a s h).1
      rw [f] at u
      simp only [round d l t _ (show s.val+d.running l < 481 by omega)]
      <;> rfl)
end Network
open Network
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have rows (d : GInput p) (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have div (k : Depot) (l : Line) (t : ℕ) :
          departed x k l t ≤ x.allocation k l + returned d x k l t ↔
          (departed x k l t:ℝ) - returned d x k l t ≤ (x.allocation k l:ℝ) := by
        rw [sub_le_iff_le_add];norm_cast
      have eq (k : Depot) (l : Line) :
          departed x k l 480 = returned d x k l 480 ↔
          (departed x k l 480:ℝ) - returned d x k l 480 = 0 := by
        rw [sub_eq_zero,Nat.cast_inj]
      have cap (k : Depot) : (∑ l, x.allocation k l) ≤ x.fleet k ↔
          (∑ l, (x.allocation k l:ℝ)) ≤ (x.fleet k:ℝ) := by norm_cast
      have tot : (∑ k,x.fleet k) ≤ ∑ k,d.capacity k ↔
          (∑ k,(x.fleet k:ℝ)) ≤ ∑ k,(d.capacity k:ℝ) := by norm_cast
      simp only [outCount,inCount] at div eq
      dsimp only [gold,WholeReference.model,feasible,submitted]
      simp only [deviation,periodCount,cap,tot]
      constructor
      · rintro ⟨leg,quota,limit,early,terminal,b,h,z⟩
        refine ⟨leg,?_,fun k => ⟨(quota k).2,(quota k).1⟩,limit,?_,?_,?_,?_,z⟩
        · exact fun l t => (four d x l t).mp (fun n => b l n t)
        · exact fun k l t ht => (div k l t.val).mp (early k l t.val ht)
        · intro k l t ht
          have f := (eq k l).mp (terminal k l)
          rw [ht]
          exact f
        · exact fun l i t => ((safe d x l (leg l) i t).mp (h l i t)).1
        · exact fun l i t => ((safe d x l (leg l) i t).mp (h l i t)).2
      · rintro ⟨leg,b,quota,limit,early,terminal,u,v,z⟩
        refine ⟨leg,fun k => ⟨(quota k).2,(quota k).1⟩,limit,?_,?_,?_,?_,z⟩
        · exact fun k l t ht => (div k l t).mpr (early k l ⟨t,by omega⟩ ht)
        · exact fun k l => (eq k l).mpr (terminal k l ⟨480,by decide⟩ rfl)
        · exact fun l n t => (four d x l t).mpr (b l t) n
        · exact fun l i t => (safe d x l (leg l) i t).mpr ⟨u l i t,v l i t⟩
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(rows d x).mp h,rfl,rfl⟩
  · exact fun d _ x h => ⟨x,(rows d x).mpr h,rfl,rfl⟩
end
#print axioms Network.four
#print axioms Network.safe
#print axioms fullClaim

theorem R20Graph : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R20Graph
#check R20Graph
#check Network.four
#check Network.safe
#check fullClaim
