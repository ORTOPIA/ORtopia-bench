import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
namespace Orders
open WholeReference
open scoped BigOperators

/-- A one-period horizon, a positive demand and positive cost rates.
    Capacity is zero, so no delivery results from nonnegative orders,
    and every constant order gives mean cost one. -/
abbrev par : GParam := ⟨1,0,1⟩
def d : GInput par := ⟨.evaluateLearning,fun _ => 1,fun _ => 0,fun _ => 1,1,1,1,1,2,fun _ => 3⟩
def idle : GPlan par := fun _ => 0
def zero : Pipeline par := fun _ => 0

theorem accepted : (gold par).accepts d := by
  simp only [gold,WholeReference.model]
  norm_num [d,par,horizon,lead,Fin.sum_univ_one,clockOK]

theorem step (x : Pipeline par) (q : ℝ) : shift x q = fun _ => q := by
  funext j
  unfold shift
  rw [dif_neg (show ¬ j.val + 1 < lead par by unfold lead; simp [par])]

theorem plug (x : Pipeline par) (q : ℝ) :
    (fun j : Fin (par.leadPred+1) =>
      if j.val = par.leadPred then q
      else ∑ r : Fin par.leadPred, if r.val=j.val then x r.succ else 0) = fun _ => q := by
  funext j
  have e : j.val = par.leadPred := by
    have u : j.val < 1 := j.isLt
    change j.val = 0
    omega
  simp [e]

theorem constantCost (q : ℝ) (hq : 0 ≤ q) (n : Nat) (x : Pipeline par)
    (hx : 0 ≤ x 0) (history : List (Observation par)) :
    physical d (fun _ => q) n history 0 x = n := by
  induction n generalizing x history with
  | zero => rw [physical,Nat.cast_zero]
  | succ n ih =>
    rw [physical]
    simp only [show ∀ o, d.mass o = 1 from fun _ => rfl,show ∀ o, d.capacity o = 0 from fun _ => rfl,
      show ∀ o, d.demand o = 1 from fun _ => rfl,show d.holding = 1 from rfl,
      show d.lost = 1 from rfl,min_eq_right hx,step]
    have c : ∀ h, physical d (fun _ => q) n h 0 (fun _ => q) = n :=
      fun h => ih _ hq h
    norm_num [par,Fin.sum_univ_one,c,add_comm]

def lift : (submitted par).Raw d :=
  (idle,(fun n i x h => physical d idle n h i x),
    (fun _ _ _ _ => True),(fun q n i x => physical d (fun _ => q) n [] i x),0,1)

theorem independent (q : ℝ) (n : Nat) (i : ℝ) (x : Pipeline par) (h : List (Observation par)) :
    physical d (fun _ => q) n h i x = physical d (fun _ => q) n [] i x := by
  induction n generalizing i x h with
  | zero => rfl
  | succ n ih =>
    rw [physical,physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only
    rw [ih _ _ (_ ++ [_]),ih _ _ ([] ++ [_])]

theorem price (q : ℝ) (hq : 0 ≤ q) (n : Nat) :
    physical d (fun _ => q) (n+1) [] 0 (fun _ => 0) / ((n:ℝ)+1) = 1 := by
  rw [constantCost q hq _ _ le_rfl,Nat.cast_add,Nat.cast_one,div_self]
  positivity

theorem typed : (submitted par).feasible d lift := by
  refine ⟨?_,trivial,?_,?_,?_,?_⟩
  · norm_num [par,d,Fin.sum_univ_one]
  · intro n i x h o _
    exact ⟨le_rfl,trivial⟩
  · intro n i x h
    refine ⟨rfl,?_⟩
    change physical d idle (n+1) h i x = _
    rw [physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [lift]
    rw [if_pos (show d.mass o > 0 from zero_lt_one),step,plug]
    simp only [max_comm]
  · intro q n i x hq
    refine ⟨rfl,?_⟩
    change physical d (fun _ => q) (n+1) [] i x = _
    rw [physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [lift]
    rw [if_pos (show d.mass o > 0 from zero_lt_one),step,plug]
    rw [independent]
    simp only [max_comm]
  · refine ⟨⟨le_rfl,zero_le_one⟩,zero_le_one,?_,?_⟩
    · intro e he
      refine ⟨0,?_⟩
      intro n _
      change physical d (fun _ => (0:ℝ)) (n+1) [] 0 (fun _ => 0) / ((n:ℝ)+1) ≤ 1+e
      rw [price 0 le_rfl]
      exact le_add_of_nonneg_right he.le
    · intro q e h m
      refine ⟨m,le_rfl,?_⟩
      change 1-e ≤ physical d (fun _ => q) (m+1) [] 0 (fun _ => 0) / ((m:ℝ)+1)
      rw [price q h.1]
      exact sub_le_self _ h.2.le

def beginning : List (Observation par) := [⟨0,fun _ => 0,0⟩]

theorem learning (x : GPlan par) (hx : (gold par).feasible d x) :
    (gold par).observe d x beginning = 1 := by
  have seen : ∃ os : List (O par), 0<os.length ∧ os.length ≤ horizon par ∧
      beginning=trace d x os [] 0 (fun _ => 0) := by
    refine ⟨[0],by decide,by decide,?_⟩
    simp [beginning,trace,d]
  have best : largest d (first par) = 1 := by
    have image : quantity d '' ((first par).active : Set (K par)) = {(0:ℝ),1} := by
      ext y
      simp [quantity,d,par,first,Fin.exists_fin_succ,eq_comm]
    rw [largest,image]
    norm_num
  have act := hx rfl
  change implements d x 1 [] 0 (fun _ => 0) (first par) at act
  rw [implements] at act
  have e := (act 0).1
  rw [best] at e
  have h : x beginning = 1 := by simpa [beginning,d] using e
  simp only [gold,WholeReference.model,if_pos seen,h]

/-- This is an algorithm-evaluation versus optimization mismatch,
    not a failure of the cost recursion for a common ordering policy. -/
theorem separated : ¬ PlanGraph.Equivalent (gold par) (submitted par) := by
  refine PlanGraph.candOnly d lift accepted typed ?_
  rintro ⟨x,hx,e,_⟩
  have a := learning x hx
  rw [e] at a
  exact zero_ne_one a
theorem dispatch {p : GParam} (x : Pipeline p) (q : ℝ) :
    (fun j : Fin (p.leadPred+1) =>
      if j.val = p.leadPred then q
      else ∑ r : Fin p.leadPred, if r.val=j.val then x r.succ else 0) = shift x q := by
  funext j
  have m : j.val < p.leadPred + 1 := j.isLt
  by_cases h : j.val = p.leadPred
  · simp [shift,h,lead]
  · have lt : j.val < p.leadPred := by omega
    rw [if_neg h,shift,dif_pos (show j.val+1 < lead p by unfold lead; omega),
        Finset.sum_eq_single (⟨j.val,lt⟩ : Fin p.leadPred)]
    · exact if_pos rfl
    · intro r _ g
      exact if_neg (fun e => g (Fin.ext e))
    · simp

/-- Equality of the primary cost on the entire random-capacity finite family.
    No assumption on the numerical instance, the horizon or the order rule,
    except membership in the published input domain and feasibility. -/
theorem finiteCost {p : GParam} {b : GInput p} (hb : (gold p).accepts b)
    (x : (submitted p).Raw b) (hx : (submitted p).feasible b x)
    (n : Nat) (i : ℝ) (v : Pipeline p) (h : List (Observation p)) :
    x.2.1 n i v h = physical b x.1 n h i v := by
  induction n generalizing i v h with
  | zero => exact (hx.2.2.2.1 0 i v h).1
  | succ n ih =>
    rw [(hx.2.2.2.1 n i v h).2, physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only
    rw [if_pos (hb.2.2.2.2.1 o).2.2,dispatch,ih]
    simp only [max_comm]

theorem totalCost {p : GParam} {b : GInput p} (hb : (gold p).accepts b)
    (x : (submitted p).Raw b) (hx : (submitted p).feasible b x) :
    ((submitted p).value b x).1 = ((gold p).value b x.1).1 := by
  change x.2.1 (p.grid*p.grid) 0 (fun _ => 0) [] = cost b x.1 (horizon p)
  rw [finiteCost hb x hx,cost,horizon,pow_two]

/-- If a common benchmark exists, replace the primary decision by an arbitrary
    nonnegative history policy. This gives every physically meaningful rule by
    zero extension off the reachable histories. -/
def insert {p : GParam} {b : GInput p} (x : (submitted p).Raw b) (a : Plan p) :
    (submitted p).Raw b :=
  (a,(fun n i v h => physical b a n h i v),fun _ _ _ _ => True,x.2.2.2)

theorem freePolicy {p : GParam} {b : GInput p} (hb : (gold p).accepts b)
    (x : (submitted p).Raw b) (hx : (submitted p).feasible b x)
    (a : Plan p) (ha : ∀ h, 0 ≤ a h) :
    (submitted p).feasible b (insert x a) := by
  refine ⟨hx.1,trivial,?_,?_,hx.2.2.2.2⟩
  · intro n i v h o _
    exact ⟨ha _,trivial⟩
  · intro n i v h
    refine ⟨rfl,?_⟩
    change physical b a (n+1) h i v = _
    rw [physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [insert]
    rw [if_pos (hb.2.2.2.2.1 o).2.2,dispatch]
    simp only [max_comm]

theorem reachable {p : GParam} {b : GInput p} (hb : (gold p).accepts b)
    (x : (submitted p).Raw b) (hx : (submitted p).feasible b x)
    (os : List (O p)) (n : Nat) (i : ℝ) (v : Pipeline p) (h : List (Observation p))
    (hs : x.2.2.1 n i v h) (ho : 0 < os.length) (hu : os.length ≤ n) :
    0 ≤ x.1 (trace b x.1 os h i v) := by
  induction os generalizing n i v h with
  | nil => simp at ho
  | cons o os ih =>
    cases n with
    | zero => simp at hu
    | succ n =>
      have act := hx.2.2.1 n i v h o ⟨hs,(hb.2.2.2.2.1 o).2.2⟩
      rw [dispatch] at act
      simp only [max_comm] at act
      rw [trace]
      dsimp only
      try simp only [max_comm]
      by_cases e : os = []
      · subst os
        exact act.1
      · exact ih n _ _ _ act.2 (List.length_pos.mpr e) (Nat.le_of_succ_le_succ hu)


end Orders
theorem oneWeek : ¬ PlanGraph.Equivalent (gold Orders.par) (submitted Orders.par) :=
  Orders.separated

/- A strictly positive stock capacity produces a strict performance gap.
    T=16, L=1, demand 2, capacity 1, upper bound 1, unit charges.
    The stage coefficient is chosen to realize the exact printed clocks. -/
namespace Sixteen
open WholeReference
abbrev par : GParam := ⟨1,0,4⟩
def d : GInput par := ⟨.evaluateLearning,fun _ => 2,fun _ => 1,fun _ => 1,1,1,1,2/Real.log 16,2,
  fun n => 2*4^(n+1)⟩
def idle : GPlan par := fun _ => 0
theorem accepted : (gold par).accepts d := by
  have log2 : 2 ≤ Real.log 16 := by
    have g := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at g
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num at *
    linarith
  have pos : 0 < Real.log 16 := lt_of_lt_of_le (by norm_num) log2
  have base : clockOK d := by
    change 0 < 2/Real.log 16 ∧ 1 ≤ (2:Nat) ∧ ((2:Nat):ℝ) = 2/Real.log 16 *
      max (Real.log ((16:Nat):ℝ)) (2*((1:Nat):ℝ)) ∧ ∀ n : Nat, 1 ≤ n →
      2 < 2*4^(n+1) ∧ ((2*4^(n+1):Nat):ℝ) = 2/Real.log 16 *
       max ((4:ℝ)^(n+1)*Real.log ((16:Nat):ℝ)) (3*((1:Nat):ℝ))
    refine ⟨by positivity,by decide,?_,?_⟩
    · norm_num [max_eq_left log2,div_mul_cancel₀ _ pos.ne']
    intro n _
    have low : 4 ≤ 4^(n+1) := by
      rw [pow_succ]
      have : 0 < 4^n := by positivity
      omega
    have lowR : (4:ℝ) ≤ 4^(n+1) := by exact_mod_cast low
    refine ⟨by omega,?_⟩
    push_cast
    rw [max_eq_left (by nlinarith : (3:ℝ)*1 ≤ 4^(n+1)*Real.log 16),← mul_assoc,mul_right_comm]
    rw [div_mul_cancel₀ _ pos.ne']
  refine ⟨by decide,zero_le_one,zero_le_one,zero_le_one,?_,?_,?_,fun _ => base⟩ <;>
    norm_num [par,d,Fin.sum_univ_one]

theorem step (x : Pipeline par) (q : ℝ) : shift x q = fun _ => q := by
  funext j
  unfold shift
  rw [dif_neg (show ¬ j.val + 1 < lead par by unfold lead; simp [par])]

theorem plug (x : Pipeline par) (q : ℝ) :
    (fun j : Fin (par.leadPred+1) =>
      if j.val = par.leadPred then q
      else ∑ r : Fin par.leadPred, if r.val=j.val then x r.succ else 0) = fun _ => q := by
  funext j
  have e : j.val = par.leadPred := by
    have u : j.val < 1 := j.isLt
    change j.val = 0
    omega
  simp [e]


theorem constantCost (q : ℝ) (n : Nat) (h : List (Observation par)) :
    physical d (fun _ => q) n h 0 (fun _ => q) = n * (2-min q 1) := by
  induction n generalizing h with
  | zero => simp [physical]
  | succ n ih =>
    have nonpos : 0+min q 1-2 ≤ 0 := by linarith [min_le_right q (1:ℝ)]
    rw [physical]
    simp only [show ∀ o, d.mass o = 1 from fun _ => rfl,show ∀ o, d.capacity o = 1 from fun _ => rfl,
      show ∀ o, d.demand o = 2 from fun _ => rfl,show d.holding = 1 from rfl,
      show d.lost = 1 from rfl,max_eq_left nonpos,max_eq_right (neg_nonneg.mpr nonpos),step,ih]
    simp [par,Fin.sum_univ_one]
    ring
theorem total (q : ℝ) (n : Nat) (h : List (Observation par)) :
    physical d (fun _ => q) (n+1) h 0 (fun _ => 0) = 2 + n*(2-min q 1) := by
  rw [physical]
  simp only [show ∀ o, d.mass o = 1 from fun _ => rfl,show ∀ o, d.capacity o = 1 from fun _ => rfl,
      show ∀ o, d.demand o = 2 from fun _ => rfl,show d.holding = 1 from rfl,
      show d.lost = 1 from rfl,step]
  norm_num [par,Fin.sum_univ_one,constantCost]
def lift : (submitted par).Raw d :=
  (idle,(fun n i x h => physical d idle n h i x),
    (fun _ _ _ _ => True),(fun q n i x => physical d (fun _ => q) n [] i x),1,1)

theorem independent (q : ℝ) (n : Nat) (i : ℝ) (x : Pipeline par) (h : List (Observation par)) :
    physical d (fun _ => q) n h i x = physical d (fun _ => q) n [] i x := by
  induction n generalizing i x h with
  | zero => rfl
  | succ n ih =>
    rw [physical,physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only
    rw [ih _ _ (_ ++ [_]),ih _ _ ([] ++ [_])]

theorem typed : (submitted par).feasible d lift := by
  refine ⟨?_,trivial,?_,?_,?_,?_⟩
  · norm_num [par,d,Fin.sum_univ_one]
  · intro n i x h o _
    exact ⟨le_rfl,trivial⟩
  · intro n i x h
    refine ⟨rfl,?_⟩
    change physical d idle (n+1) h i x = _
    rw [physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [lift]
    rw [if_pos (show d.mass o > 0 from zero_lt_one),step,plug]
    simp only [max_comm]
  · intro q n i x hq
    refine ⟨rfl,?_⟩
    change physical d (fun _ => q) (n+1) [] i x = _
    rw [physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [lift]
    rw [if_pos (show d.mass o > 0 from zero_lt_one),step,plug]
    rw [independent]
    simp only [max_comm]

  · refine ⟨⟨zero_le_one,le_rfl⟩,zero_le_one,?_,?_⟩
    · intro e he
      obtain ⟨m,hm⟩ := exists_nat_gt (1/e)
      refine ⟨m,?_⟩
      intro n hn
      change physical d (fun _ => (1:ℝ)) (n+1) [] 0 (fun _ => 0) / ((n:ℝ)+1) ≤ 1+e
      rw [total,div_le_iff (by positivity),min_self]
      have k : 1/e < (n:ℝ) := lt_of_lt_of_le hm (Nat.cast_le.mpr hn)
      nlinarith [(div_lt_iff he).mp k]
    · intro q e h m
      refine ⟨m,le_rfl,?_⟩
      change 1-e ≤ physical d (fun _ => q) (m+1) [] 0 (fun _ => 0) / ((m:ℝ)+1)
      rw [total,le_div_iff (by positivity)]
      have z : (0:ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith [h.2,min_le_right q (1:ℝ)]

theorem best (l : Learner par) (ha : l.active = Finset.univ) : largest d l = 1 := by
  rw [largest,ha]
  refine IsGreatest.csSup_eq ⟨?_,?_⟩
  · exact ⟨⟨4,by decide⟩,Finset.mem_univ _,by norm_num [quantity,par,d]⟩
  · rintro _ ⟨k,_,rfl⟩
    have b : k.val ≤ 4 := Nat.le_of_lt_succ k.isLt
    have c : (k.val:ℝ) ≤ 4 := by exact_mod_cast b
    norm_num [quantity,d,par]
    linarith

theorem follows (x : GPlan par) (n : Nat) (h : List (Observation par)) (i : ℝ)
    (v : Pipeline par) (l : Learner par) (ha : l.active = Finset.univ) (he : l.epoch=1)
    (hl : l.age+n ≤ 16) (hx : implements d x n h i v l) :
    physical d x n h i v = physical d (fun _ => 1) n h i v := by
  induction n generalizing h i v l with
  | zero => rfl
  | succ n ih =>
    rw [implements] at hx
    rw [physical,physical]
    apply Finset.sum_congr rfl
    intro o _
    obtain ⟨act,tail⟩ := hx o
    dsimp only at act tail ⊢
    rw [best l ha] at act
    rw [act] at tail ⊢
    have no : l.age+1 ≠ d.epochLength l.epoch := by
      rw [he]
      change l.age+1 ≠ 32
      omega
    rw [ih _ _ _ _ (by simp only [learn,if_neg no,ha]) (by simp only [learn,if_neg no]; exact he) (by
         simp only [learn,if_neg no];omega) tail]

theorem actual (x : GPlan par) (hx : (gold par).feasible d x) : ((gold par).value d x).1 = 17 := by
  have impl : implements d x 16 [] 0 (fun _ => 0) (first par) := hx rfl
  change physical d x 16 [] 0 (fun _ => 0) = 17
  rw [follows x 16 [] 0 (fun _ => 0) (first par) rfl rfl (by decide) impl,total 1 15]
  norm_num
theorem submittedCost : ((submitted par).value d lift).1 = 32 := by
  change physical d (fun _ => 0) 16 [] 0 (fun _ => 0) = 32
  rw [total 0 15]
  norm_num
end Sixteen
theorem effective : ¬ PlanGraph.Equivalent (gold Sixteen.par) (submitted Sixteen.par) := by
  refine PlanGraph.candOnly Sixteen.d Sixteen.lift Sixteen.accepted Sixteen.typed ?_
  rintro ⟨x,hx,_,e⟩
  have h := Sixteen.actual x hx
  have z := congrArg Prod.fst e
  rw [Sixteen.submittedCost,h] at z
  norm_num at z
end
#print axioms oneWeek
#print axioms Sixteen.accepted
#print axioms Sixteen.total
#print axioms Sixteen.typed
#print axioms Sixteen.follows
#print axioms Sixteen.actual
#print axioms Sixteen.submittedCost
#print axioms Orders.typed
#print axioms Orders.learning
#print axioms Orders.totalCost
#print axioms Orders.freePolicy
#print axioms Orders.reachable
#print axioms effective

noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
/- General clocks. Every integral N ≥ 2 defines κ₂=N/log 16. The
   constant can dominate any fixed appendix bound, including simultaneous
   bounds. T, L, costs, observations and policies remain unchanged. -/
namespace LongClock
open Sixteen WholeReference

def input (N : ℕ) : GInput par :=
  {Sixteen.d with epochConstant := (N:ℝ) / Real.log 16
                  burn := N
                  epochLength := fun n => N * 4^(n+1)}

theorem logBound : 2 ≤ Real.log 16 := by
  have e := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at e
  rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
  norm_num at *
  linarith

theorem clocks (N : ℕ) (h : 2 ≤ N) : clockOK (input N) := by
  have pos : 0 < Real.log 16 := lt_of_lt_of_le (by norm_num) logBound
  have hN : 0 < N := by omega
  change 0 < (N:ℝ)/Real.log 16 ∧ 1 ≤ N ∧ (N:ℝ) = (N:ℝ)/Real.log 16 *
    max (Real.log ((16:Nat):ℝ)) (2*((1:Nat):ℝ)) ∧ ∀ n : Nat, 1 ≤ n →
    N < N*4^(n+1) ∧ ((N*4^(n+1):Nat):ℝ) = (N:ℝ)/Real.log 16 *
     max ((4:ℝ)^(n+1)*Real.log ((16:Nat):ℝ)) (3*((1:Nat):ℝ))
  refine ⟨by positivity,by omega,?_,?_⟩
  · norm_num [max_eq_left logBound,div_mul_cancel₀ _ pos.ne']
  intro n _
  have low : 4 ≤ 4^(n+1) := by
    rw [pow_succ]
    have : 0 < 4^n := by positivity
    omega
  have lowR : (4:ℝ) ≤ 4^(n+1) := by exact_mod_cast low
  refine ⟨by nlinarith,?_⟩
  push_cast
  rw [max_eq_left (by nlinarith [logBound] : (3:ℝ)*1 ≤ 4^(n+1)*Real.log 16),
    ← mul_assoc,mul_right_comm,div_mul_cancel₀ _ pos.ne']

theorem legal (N : ℕ) (h : 2 ≤ N) : (gold par).accepts (input N) := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := Sixteen.accepted
  exact ⟨a,b,c,d,e,f,g,fun _ => clocks N h⟩

/-- No occurrence of the phase clock in the submitted feasibility or
    objective. Both claims follow by definitional reduction. -/
theorem allowed (N : ℕ) : (submitted par).feasible (input N) Sixteen.lift :=
  Sixteen.typed
theorem idleCost (N : ℕ) : ((submitted par).value (input N) Sixteen.lift).1 = 32 :=
  Sixteen.submittedCost

theorem phase (N : ℕ) (h : 2 ≤ N) (l : Learner par) (age : l.age < 16) (he : l.epoch=1) :
    l.age+1 ≠ (input N).epochLength l.epoch := by
  rw [he]
  change l.age+1 ≠ N*16
  omega

/-- The specified learner actually has a feasible policy. -/
theorem implementOne (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (h : List (Observation par)) (i : ℝ)
    (v : Pipeline par) (l : Learner par) (ha : l.active = Finset.univ) (he : l.epoch=1)
    (hl : l.age+n ≤ 16) :
    implements (input N) (fun _ => 1) n h i v l := by
  induction n generalizing h i v l with
  | zero => trivial
  | succ n ih =>
    rw [implements]
    intro o
    have no := phase N hN l (by omega) he
    refine ⟨(Sixteen.best l ha).symm,?_⟩
    apply ih
    · simp only [learn,if_neg no,ha]
    · simp only [learn,if_neg no]
      exact he
    · simp only [learn,if_neg no]
      omega

theorem follows (N : ℕ) (hN : 2 ≤ N) (x : GPlan par) (n : ℕ)
    (h : List (Observation par)) (i : ℝ) (v : Pipeline par) (l : Learner par)
    (ha : l.active = Finset.univ) (he : l.epoch=1) (hl : l.age+n ≤ 16)
    (hx : implements (input N) x n h i v l) :
    physical (input N) x n h i v = physical Sixteen.d (fun _ => 1) n h i v := by
  induction n generalizing h i v l with
  | zero => rfl
  | succ n ih =>
    rw [implements] at hx
    rw [physical,physical]
    apply Finset.sum_congr rfl
    intro o _
    obtain ⟨act,tail⟩ := hx o
    dsimp only at act tail ⊢
    have eq : largest (input N) l = 1 := Sixteen.best l ha
    rw [eq] at act
    rw [act] at tail ⊢
    have no := phase N hN l (by omega) he
    rw [ih _ _ _ _ (by simp only [learn,if_neg no,ha]) (by simp only [learn,if_neg no]; exact he) (by
         simp only [learn,if_neg no];omega) tail]
    rfl

theorem actual (N : ℕ) (hN : 2 ≤ N) (x : GPlan par) (hx : (gold par).feasible (input N) x) :
    ((gold par).value (input N) x).1 = 17 := by
  have impl : implements (input N) x 16 [] 0 (fun _ => 0) (first par) := hx rfl
  change physical (input N) x 16 [] 0 (fun _ => 0) = 17
  rw [follows N hN x 16 [] 0 (fun _ => 0) (first par) rfl rfl (by decide) impl,Sixteen.total 1 15]
  norm_num

def gapAt (N : ℕ) :=
  (gold par).accepts (input N) ∧
  (gold par).feasible (input N) (fun _ => 1) ∧
  (∀ x, (gold par).feasible (input N) x → ((gold par).value (input N) x).1 = 17) ∧
  (submitted par).feasible (input N) Sixteen.lift ∧
  ((submitted par).value (input N) Sixteen.lift).1 = 32 ∧
  ¬ ∃ x, (gold par).feasible (input N) x ∧
    (gold par).value (input N) x = (submitted par).value (input N) Sixteen.lift

theorem all (N : ℕ) (hN : 2 ≤ N) : gapAt N := by
  refine ⟨legal N hN,fun _ => implementOne N hN 16 [] 0 (fun _ => 0) (first par)
    rfl rfl (by decide),actual N hN,allowed N,idleCost N,?_⟩
  rintro ⟨x,hx,e⟩
  have g := congrArg Prod.fst e
  rw [actual N hN x hx,idleCost] at g
  norm_num at g

theorem arbitrarilyLarge (B : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    B < (input N).epochConstant ∧ gapAt N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B * Real.log 16)
  refine ⟨max k 2,?_⟩
  intro N h
  have pos : 0 < Real.log 16 := lt_of_lt_of_le (by norm_num) logBound
  exact ⟨(lt_div_iff pos).mpr (hk.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans h))),
    all N ((le_max_right _ _).trans h)⟩

/-- Specializing to the appendix's Dmax=2 and demand minus supply gap=1.
    The quoted concentration constants themselves need not be known. -/
theorem appendix (κ₁ la : ℝ) (_tail : 0 < κ₁) (_rate : 0 < la) (_defined : la ≠ 1) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    max (2*κ₁/1) (4*2/(1:ℝ)^2) ≤ (input N).epochConstant ∧
    max 4 (2*(2+1+κ₁)) ≤ (input N).epochConstant ∧
    24/(1-la) ≤ (input N).epochConstant ∧ 12*2^2 ≤ (input N).epochConstant ∧ gapAt N := by
  obtain ⟨n,h⟩ := arbitrarilyLarge (max (max (2*κ₁/1) (4*2/(1:ℝ)^2))
     (max (max 4 (2*(2+1+κ₁))) (max (24/(1-la)) (12*2^2))))
  refine ⟨n,fun N hN => ?_⟩
  obtain ⟨k,g⟩ := h N hN
  simp only [max_lt_iff] at k
  exact ⟨max_le k.1.1.le k.1.2.le,max_le k.2.1.1.le k.2.1.2.le,k.2.2.1.le,k.2.2.2.le,g⟩
end LongClock
end
#print axioms LongClock.clocks
#print axioms LongClock.legal
#print axioms LongClock.allowed
#print axioms LongClock.implementOne
#print axioms LongClock.follows
#print axioms LongClock.actual
#print axioms LongClock.all
#print axioms LongClock.arbitrarilyLarge
#print axioms LongClock.appendix


-- Require the full proposition on this run’s reference and submitted terms.
theorem R10CheckedClaim : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => effective (h Sixteen.par)
#print axioms R10CheckedClaim
