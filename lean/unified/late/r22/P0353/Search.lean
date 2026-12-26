import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
noncomputable section
open Classical
set_option maxRecDepth 4500

namespace TrainScope
-- Two OD pairs, one common cargo type, two dedicated trains, each compatible
-- with one pair. All irrelevant distance/handling/time/cost slots are zero.
-- false = short path O0→M→D, true = long path O1→M→D.
structure Plan where
  qty : Bool → Bool → ℝ
  use : Bool → Bool → Bool
  dispatch : Bool → Bool
  depart : Bool → ℝ
  visit : Bool → Bool → Bool
  sequenceNo : Bool → Bool → ℕ
  fromOrigin : Bool → Bool → Bool → Bool
  loopArc : Bool → Bool → Bool
  toDest : Bool → Bool → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0
-- start, end, flow, sequence, stations. One middle node; zero-time,
-- zero-cost arcs O→D and unused role coordinates can be padded by zeros.
def path (x : Plan) (r k : Bool) :=
  (∀ i, x.fromOrigin r k i = decide (i=r)) ∧ x.toDest r k=true ∧
  bit (x.fromOrigin r k false) + bit (x.fromOrigin r k true) + bit (x.loopArc r k) =
    bit (x.visit r k) ∧
  bit (x.loopArc r k)+bit (x.toDest r k)=bit (x.visit r k) ∧
  0 < x.sequenceNo r k ∧ (1:ℝ) ≤ 10*(1-bit (x.loopArc r k))
-- specialDue, handling = 0, due = 7. The same departure is shared across ODs.
def due (x : Plan) (r k : Bool) :=
  x.depart k + bit (x.fromOrigin r k false) + 6*bit (x.fromOrigin r k true) +
  bit (x.toDest r k) ≤ 7
-- dispatch, amount, demand, match, specialService, trainLimit, stationLimit.
def domain (x : Plan) :=
  (∀ k, 0 ≤ x.depart k) ∧
  (∀ r k, 0 ≤ x.qty r k ∧ x.qty r k ≤ 10*bit (x.use r k) ∧
    (r≠k → x.qty r k=0 ∧ x.use r k=false) ∧
    bit (x.use r k) ≤ bit (x.dispatch k) ∧
    bit (x.use r k)*(5-x.depart k) ≤ 0) ∧
  (∀ r, x.qty r false + x.qty r true ≤ 1) ∧
  (∀ k, x.qty false k+x.qty true k ≤ 1) ∧
  x.qty false false+x.qty false true+x.qty true false+x.qty true true ≤ 2
-- linkLimit per arc = 2. No arc can carry more than the total volume.
def linkLimit (x : Plan) :=
  ∀ a b : Bool, x.qty false false * bit a + x.qty true true * bit b ≤ 2
def fits (allTrains : Bool) (x : Plan) :=
  domain x ∧ linkLimit x ∧ ∀ r k, (allTrains=true ∨ r=k) → path x r k ∧ due x r k
def profit (x : Plan) := x.qty false false+x.qty false true+x.qty true false+x.qty true true
def test (send : Bool) : Plan :=
  ⟨fun r k => if r || k then 0 else bit send,
   fun r k => !r && !k && send, fun k => !k && send,
   fun k => if k then 0 else 5*bit send, fun _ _ => true,
   fun _ _ => 1, fun r _ i => decide (i=r), fun _ _ => false, fun _ _ => true⟩
theorem attain : fits false (test true) ∧ profit (test true)=1 ∧
    fits true (test false) ∧ profit (test false)=0 := by
  norm_num [fits,test,profit,domain,linkLimit,path,due,bit,Bool.forall_bool]
theorem late (x : Plan) (r : Bool) (hs : domain x) (hh : path x true r ∧ due x true r) :
    x.qty r r=0 := by
  have hh' := hh.2
  unfold due at hh'
  rw [hh.1.1 false,hh.1.1 true,hh.1.2.1] at hh'
  norm_num [bit] at hh'
  obtain ⟨lo,up,_,_,ready⟩ := hs.2.1 r r
  cases h : x.use r r <;> norm_num [h,bit] at up ready <;> linarith
theorem gap :
    (∀ x, fits false x → profit x ≤ 1) ∧ (∀ x, fits true x → profit x=0) ∧
    fits false (test true) ∧ profit (test true)=1 ∧ fits true (test false) ∧ profit (test false)=0 := by
  refine ⟨?_,?_,attain⟩
  · intro x h
    have l := late x true h.1 (h.2.2 true true (Or.inr rfl))
    have m := ((h.1.2.1 true false).2.2.1 (by decide)).1
    unfold profit
    linarith [h.1.2.2.1 false]
  · intro x h
    have l := late x true h.1 (h.2.2 true true (Or.inr rfl))
    have k := late x false h.1 (h.2.2 true false (Or.inl rfl))
    have m := ((h.1.2.1 true false).2.2.1 (by decide)).1
    have n := ((h.1.2.1 false true).2.2.1 (by decide)).1
    unfold profit
    linarith
#print axioms gap
end TrainScope
end
