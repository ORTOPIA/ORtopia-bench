import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity

/- A time slot is not a timestamp.  The adjacent physical gaps are 1 and 2.
   This example needs no valve, no tank, and no choice of head date. -/
namespace PumpClock
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 5500
abbrev q : Parameter := ⟨2,1,2,fun _ _ _ => 0⟩
def datum : Input q :=
  ⟨fun _ => .demand,fun _ => .pump,fun _ => 0,fun _ => 1,
    fun _ _ => 0,fun _ _ => 2,fun _ _ => 1,fun _ _ => 0,
    fun i t => if t.val=1 then (if i.val=0 then 1 else -1) else 0,
    fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 0,
    fun _ _ => 0,fun _ _ => 1,fun _ _ s => if s then 1 else 0,
    fun _ => 1,fun _ => 1,fun _ => 1,fun _ => -1,fun _ => 2,
    fun _ _ => 1,fun _ _ => 1,fun _ => 1,1,1,
    fun t => if t.val=2 then 3 else t.val,fun t => if t.val=1 then 2 else 1,
    fun _ _ _ i => i.val⟩
def plan : Plan q :=
  ⟨fun _ _ => 1,fun _ t => if t.val=1 then 1 else 0,fun _ t => decide (t.val=1)⟩
def sol : Decision q :=
  ⟨plan,plan.running,plan.running,fun _ t => decide (t.val=2),
    fun _ _ _ => 0,fun _ _ => 0,fun _ t _ i => if t.val=1 ∧ i.val=1 then 1 else 0,
    fun _ t _ i => decide (t.val=1 ∧ i.val=1)⟩
theorem expSame (x : ℝ) : expReal x = Real.exp x := by
  have mono : Monotone (fun n : ℕ => ∑ k ∈ Finset.range n, |x|^k/(k.factorial:ℝ)) := by
    intro i j h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; positivity)
  have hs : HasSum (fun n : ℕ => |x|^n/(n.factorial:ℝ)) (Real.exp |x|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ |x|
  have lub := isLUB_of_tendsto_atTop mono hs.tendsto_sum_nat
  have eq := lub.csSup_eq (Set.range_nonempty _)
  unfold expReal
  rw [eq]
  split
  · rename_i h
    rw [abs_of_neg h,Real.exp_neg,inv_inv]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]


theorem powerOne (x : ℝ) : power 1 x = 1 := by
  have top : IsGreatest {z : ℝ | expReal z ≤ 1} 0 := by
    constructor
    · change expReal 0 ≤ 1
      simp [expSame]
    · intro z h
      change expReal z ≤ 1 at h
      simpa [expSame] using h
  simp only [power,top.csSup_eq]
  norm_num [expSame]
theorem good : (model q).accepts datum := by
  refine ⟨fun e => ?_,fun e t s => ?_,fun i t => ?_⟩
  · norm_num [datum]
  · refine ⟨?_,?_,fun _ => ⟨fun i => ?_,?_⟩⟩
    · cases s <;> norm_num [datum]
    · norm_num [datum]
    · norm_num [datum]
    · intro a b h
      exact Nat.cast_lt.mpr h
  · simp [datum]
theorem network : ∀ i, JunctionMode.nodes (JunctionMode.pureNode datum i) datum sol i := by
  norm_num [JunctionMode.nodes,JunctionMode.pureNode,datum,sol,plan,q,Node,Time,Link,Date,box,bit,
    nodeFlow,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.ext_iff]
theorem arcs : ∀ e t, localArc datum sol e t := by
  norm_num [localArc,datum,sol,plan,q,Time,Link,box,bit,dirFlow,dirFlag,Dir,
    Fin.forall_fin_succ,Fin.val_succ,Bool.forall_bool]
theorem clock : ∀ e, pumpTime datum sol e := by
  norm_num [pumpTime,datum,sol,plan,q,Time,Link,bit,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Fin.val_succ]
  decide
theorem curves : ∀ e t, envelope datum sol e t true := by
  have e0 : power 0 2 = 0 := by norm_num [power]
  have e1 : power 0 1 = 0 := by norm_num [power]
  norm_num [envelope,datum,sol,plan,q,Time,Link,Point,box,bit,dirFlow,dirFlag,powerOne,e0,e1,
    Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
  decide
theorem dates : (∀ i, 0 < datum.duration i) ∧ ∀ i j : Time q,
    i.val + 1 = j.val → datum.stamp j = datum.stamp i + datum.duration i := by
  norm_num [datum,q,Time,Fin.forall_fin_succ,Fin.val_succ]
theorem reference (k : Time q → Date q) : Reachable (ArcDates.indexed q k) datum plan 2 := by
  refine ⟨sol,⟨network,arcs,fun e _ => clock e,?_⟩,rfl,?_⟩
  · intro e t s h
    have hs : s = true := by simpa [datum] using h
    subst s
    exact curves e t
  · dsimp only [ArcDates.indexed,model,datum,sol,plan,q]
    norm_num [Time,Link,bit,
      Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
theorem noSlotWidth : ¬ ∃ k : ℝ, ∀ i j : Time q,
    (datum.stamp j ≤ datum.stamp i + datum.minOn ↔ (j.val:ℝ) ≤ (i.val:ℝ)+k) := by
  rintro ⟨k,h⟩
  have a := h 0 1
  have b := h 1 2
  norm_num [datum] at a b
  linarith
/-- The disagreement survives projecting away the entire plan.  Balance
    fixes each flow, then the pump's two bounds force all three bits. -/
theorem noFeasible (x : (submitted q).Raw datum) :
    ¬ (submitted q).feasible datum x := by
  intro hx
  have force (t : Time q) : x.1.running 0 t = decide (t.val = 1) := by
    have f := hx.2.1 0 t
    have lo := (hx.2.2.2.2.1 0 t).2.1
    have hi := (hx.2.2.2.2.1 0 t).2.2.1
    norm_num [datum,q,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff] at f
    by_cases e : t.val = 1 <;> cases b : x.1.running 0 t <;>
      norm_num [datum,e,b,f] at f lo hi ⊢
  have h := (hx.2.2.2.2.2.2.2.2.1 0 rfl).2
  have a := (h 1 0).1
  have b := (h 1 2).2.1
  cases hs : (x.2 0 1).1.2.1 <;> norm_num [force,hs,datum] at a b
theorem blocked (v : ℝ) : ¬ Reachable (submitted q) datum plan v := by
  rintro ⟨x,hx,_,_⟩
  exact noFeasible x hx
theorem separate (k : Time q → Date q) : ¬ Equivalent (ArcDates.indexed q k) (submitted q) := by
  intro eq
  exact blocked 2 ((eq.2 datum good plan 2).mp (reference k))
theorem public : ¬ Equivalent (model q) (submitted q) := by
  intro eq
  apply blocked 2
  apply (eq.2 datum good plan 2).mp
  refine ⟨sol,⟨?_,arcs,fun e _ => clock e,?_⟩,rfl,?_⟩
  · norm_num [nodesOK,datum,sol,plan,q,Node,Time,Link,Date,box,bit,
      nodeFlow,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.ext_iff]
  · intro e t s h
    have hs : s = true := by simpa [datum] using h
    subst s
    exact curves e t
  · dsimp only [model,datum,sol,plan,q]
    norm_num [Time,Link,bit,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
end
end PumpClock
#print axioms PumpClock.expSame
#print axioms PumpClock.powerOne
#print axioms PumpClock.good
#print axioms PumpClock.network
#print axioms PumpClock.arcs
#print axioms PumpClock.clock
#print axioms PumpClock.curves
#print axioms PumpClock.dates
#print axioms PumpClock.reference
#print axioms PumpClock.noSlotWidth
#print axioms PumpClock.noFeasible
#print axioms PumpClock.blocked
#print axioms PumpClock.separate
#print axioms PumpClock.public
