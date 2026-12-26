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
variable {p : GParam}
theorem peakZero (e : Fin 2) : e.val = 0 ↔ e = 0 := ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩
theorem sumSel {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j ∈ s then f j else 0) = ∑ j ∈ s, f j := by
  rw [← Finset.sum_filter,show Finset.univ.filter (fun j => j ∈ s) = s by ext; simp]
theorem day {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ j : Fin n, if ∃ i : Fin n, i.val = j.val ∧ i ∈ s then f j else 0) = ∑ j ∈ s, f j := by
  rw [← sumSel s f]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ s
  · have ex : ∃ i : Fin n,i.val = j.val ∧ i ∈ s := ⟨j,rfl,h⟩
    rw [if_pos ex,if_pos h]
  · have no : ¬∃ i : Fin n,i.val = j.val ∧ i ∈ s := by
      rintro ⟨i,e,w⟩
      exact h (Fin.ext e ▸ w)
    rw [if_neg no,if_neg h]
theorem prev {n : ℕ} (f : Fin n → ℝ) (a : ℝ) (j : Fin n) :
    (if j.val = 0 then a else ∑ i : Fin n,if i.val+1=j.val then f i else 0) =
    if j.val = 0 then a else f ⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
  by_cases z : j.val = 0
  · simp [z]
  · rw [if_neg z,if_neg z]
    let l : Fin n := ⟨j.val-1,by omega⟩
    rw [Finset.sum_eq_single l]
    · rw [if_pos (show l.val+1=j.val by dsimp [l];omega)]
    · intro i _ ne
      apply if_neg
      intro e
      apply ne
      apply Fin.ext
      dsimp [l]
      omega
    · intro e
      exact (e (Finset.mem_univ _)).elim
theorem toInt (i j : ℕ) (u : ℤ) : ((i:ℝ)<(j:ℝ)+(u:ℝ)) ↔ (i:ℤ)<(j:ℤ)+u := by
  exact_mod_cast (show ((i:ℤ):ℝ) < (((j:ℤ)+u:ℤ):ℝ) ↔ (i:ℤ)<(j:ℤ)+u from Int.cast_lt)
theorem upto {n : ℕ} (t : Fin n) (f : Fin n → ℝ) :
    (∑ a,if a ≤ t then f a else 0) = (∑ a,if a < t then f a else 0) + f t := by
  have selfSum : (∑ a,if a=t then f a else 0) = f t := by simp
  rw [← selfSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rcases lt_trichotomy a t with l|e|r
  · simp [l,l.le,l.ne]
  · simp [e]
  · simp [r.not_le,not_lt.mpr r.le,r.ne']
theorem endHold (d : GInput p) (x : GPlan p) (t : Period p) (e : Peak) (s : Position) :
    d.initialHolding t e s + (∑ a, if a ≤ t then x.trade a t e s else 0) = holding d x t t e s := by
  rw [upto,← add_assoc]
  rfl
theorem allGas (x : GPlan p) (t : Period p) (after : ∀ a,¬a ≤ t → x.gasTrade a t = 0) :
    (∑ a,if a ≤ t then x.gasTrade a t else 0) = ∑ a,x.gasTrade a t := by
  apply Finset.sum_congr rfl
  intro a _
  split
  · rfl
  · next h => exact (after a h).symm

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,model,submitted,feasible]
  simp only [peakZero,sumSel,prev,endHold,forall_eq]
  constructor
  · rintro ⟨book,liq,profit,balance,commit,loss⟩
    have trading (a t : Period p) (h : a ≤ t) := (if_pos h).mp (book a t)
    have closed (a t : Period p) (h : ¬a ≤ t) := (if_neg h).mp (book a t)
    refine ⟨?_,liq,?_,?_,?_,?_,balance,?_,fun t => (profit t).1,?_⟩
    · intro a t e s
      split
      · next le =>
        obtain ⟨lo,hi,up⟩ := (trading a t le).2 e s
        refine ⟨⟨lo,hi⟩,add_nonneg (add_nonneg (hd.2.1 t e s) ?_) lo,up⟩
        apply Finset.sum_nonneg
        intro j _
        split
        · next h => exact ((trading j t (h.le.trans le)).2 e s).1
        · exact le_rfl
      · next n => exact (closed a t n).2 e s
    · intro a t
      split
      · next le =>
        refine ⟨add_nonneg (hd.2.2 t) ?_,(trading a t le).1⟩
        apply Finset.sum_nonneg
        intro j _
        split
        · next h => exact (trading j t (h.trans le)).1
        · exact le_rfl
      · next n => exact (closed a t n).1
    · intro i t j
      obtain ⟨lo,hi,sc,av,_⟩ := commit i t j
      exact ⟨⟨lo,hi⟩,sc,av⟩
    · intro i t j k e
      exact ((commit i t j).2.2.2.2 k e.1).1 (le_sub_iff_add_le.mpr e.2)
    · intro i t j k e
      exact ((commit i t j).2.2.2.2 k e.1).2 (le_sub_iff_add_le.mpr e.2)
    · intro t
      rw [allGas x t (fun a n => (closed a t n).1)]
      exact (profit t).2
    · intro k
      simp only [day]
      exact loss k
  · rintro ⟨trades,liq,gas,gen,up,down,balance,gcost,profit,loss⟩
    refine ⟨?_,liq,?_,balance,?_,?_⟩
    · intro a t
      split
      · next h =>
        refine ⟨((if_pos h).mp (gas a t)).2,?_⟩
        intro e s
        obtain ⟨⟨lo,hi⟩,_,lim⟩ := (if_pos h).mp (trades a t e s)
        exact ⟨lo,hi,lim⟩
      · next h =>
        exact ⟨(if_neg h).mp (gas a t),fun e s => (if_neg h).mp (trades a t e s)⟩
    · intro t
      specialize gcost t
      rw [allGas x t (fun a n => (if_neg n).mp (gas a t))] at gcost
      exact ⟨profit t,gcost⟩
    · intro i t j
      obtain ⟨⟨lo,hi⟩,sc,av⟩ := gen i t j
      exact ⟨lo,hi,sc,av,fun k lt => ⟨fun h => up i t j k ⟨lt,le_sub_iff_add_le.mp h⟩,fun h => down i t j k ⟨lt,le_sub_iff_add_le.mp h⟩⟩⟩
    · intro k
      specialize loss k
      simp only [day] at loss
      exact loss

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  simp only [peakZero,sumSel]
  <;> rfl
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d hd x).mp h,rfl,(cost d x).symm⟩
  · intro d hd x h
    exact ⟨x,(same d hd x).mpr h,rfl,cost d x⟩
end
#print axioms upto
#print axioms prev
#print axioms same
#print axioms fullClaim



#check fullClaim

theorem R20Graph : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R20Graph
#check R20Graph
#check upto
#check prev
#check same
#check fullClaim
