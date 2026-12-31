import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases


/- Frozen P0478.txt, coordinates only. This file does not identify a public
   GPlan, choose any optimiser, or fix any external input by convention. -/
namespace Layers478
noncomputable section

-- Lines 207–208. The order on the emitted jobs is supplied externally.
def fromM1 {K A : Type} (y : K → A → ℕ → ℝ) (W : K → A → ℝ)
    (k : K) (a : A) (work : ℝ) : Prop := y k a 0 = 1 ∧ work = W k a

theorem currentOnly {K A : Type} (y : K → A → ℕ → ℝ) (W : K → A → ℝ)
    (k : K) (a : A) :
    (∃ w, fromM1 y W k a w) ↔ y k a 0 = 1 := by
  constructor
  · rintro ⟨_, current, _⟩
    exact current
  · exact fun h => ⟨W k a, h, rfl⟩

structure Slot where
  s : ℝ
  f : ℝ
  e : ℝ
  D : ℝ

def duration (j : Slot) := j.f - j.s

-- Lines 244,246. M is also the upper bound on duration in line 409.
def effective (τ : ℝ) (j : Slot) : Prop :=
  j.D = j.e * (duration j - τ) ∧ 0 ≤ j.D

def linear (τ M : ℝ) (j : Slot) : Prop :=
  j.D ≤ (M - τ) * j.e ∧ duration j - τ - M * (1 - j.e) ≤ j.D ∧
  j.D ≤ duration j - τ ∧ 0 ≤ j.D

theorem extraDuration (τ M : ℝ) (j : Slot) (h : linear τ M j) :
    τ ≤ duration j := by
  linarith only [h.2.2.1, h.2.2.2]

-- Evaluator-side repair only. Never substitute this in the original grade.
-- Gate the setup deduction, not the duration, in the third inequality.
def repaired (τ M : ℝ) (j : Slot) : Prop :=
  j.D ≤ (M - τ) * j.e ∧ duration j - τ - M * (1 - j.e) ≤ j.D ∧
  j.D ≤ duration j - τ * j.e ∧ 0 ≤ j.D

theorem repairExact (τ M : ℝ) (j : Slot) (setup : 0 ≤ τ)
    (lo : 0 ≤ duration j) (hi : duration j ≤ M) (binary : j.e = 0 ∨ j.e = 1) :
    repaired τ M j ↔ effective τ j := by
  rcases binary with off | enabled
  · simp only [repaired, effective, off, mul_zero, zero_mul, sub_zero, mul_one]
    constructor
    · rintro ⟨h, _, _, n⟩
      exact ⟨le_antisymm h n,n⟩
    · rintro ⟨h,n⟩
      exact ⟨le_of_eq h,by linarith,by linarith,n⟩
  · simp only [repaired, effective, enabled, mul_one, one_mul, sub_self, mul_zero, sub_zero]
    constructor
    · rintro ⟨_, l, u, n⟩
      exact ⟨le_antisymm u l,n⟩
    · rintro ⟨h,n⟩
      exact ⟨by linarith,le_of_eq h.symm,le_of_eq h,n⟩

-- Exact discrepancy, with no sign assumption on τ or M.
theorem disabled (τ M : ℝ) (j : Slot) (off : j.e = 0) :
    linear τ M j ↔ effective τ j ∧ τ ≤ duration j ∧ duration j ≤ τ + M := by
  simp only [linear, effective, off, zero_mul, mul_zero, sub_zero, mul_one]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨⟨le_antisymm ha hd,hd⟩,by linarith,by linarith⟩
  · rintro ⟨⟨ha,hd⟩,hb,hc⟩
    exact ⟨le_of_eq ha,by linarith,by linarith,hd⟩

-- Lines 231–240,244,409. A single tariff interval [0,6], J=2,
-- minimum duration 1, gap-pair count 0, ε=1, M=11, setup=5, work=1.
-- Overlaps (line 251) are defined by endpoints, not free feasibility tests.
def boundaries (j : Slot) : Prop :=
  (j.e = 0 ∨ j.e = 1) ∧ 1 ≤ duration j ∧ duration j ≤ 11 ∧
  (j.s ≤ 6 → j.f ≤ 6) ∧ (j.e = 1 ↔ j.f ≤ 6) ∧
  j.f ≤ 6 + 11 * (1 - j.e) ∧ 6 + 1 - 11 * j.e ≤ j.s

def schedule (a b : Slot) : Prop :=
  0 ≤ a.s ∧ b.f ≤ 6 + 2 * 2 * 1 ∧ a.f ≤ b.s ∧ b.e ≤ a.e ∧
  boundaries a ∧ boundaries b ∧ 1 ≤ a.D + b.D

-- At this input the feasibility of M2 itself changes, not just the
-- membership of one arbitrarily selected schedule.
theorem feasibilityChanges :
    (∃ a b, schedule a b ∧ effective 5 a ∧ effective 5 b) ∧
    ¬ ∃ a b, schedule a b ∧ linear 5 11 a ∧ linear 5 11 b := by
  constructor
  · refine ⟨⟨0,6,1,1⟩, ⟨7,8,0,0⟩, ?_⟩
    norm_num [schedule, boundaries, effective, duration]
  · rintro ⟨a,b,⟨hs,hf,ho,_,_,hb,_⟩,ha',hb'⟩
    have da := extraDuration _ _ _ ha'
    have db := extraDuration _ _ _ hb'
    unfold duration at da db
    have nocross := hb.2.2.2.1
    have late : 6 < b.s := by
      by_contra! h
      linarith only [hs,ho,da,db,nocross h]
    linarith only [late,db,hf]

-- Lines 47,269,369. Default full duration, with skipped slots omitted.
-- Alternative data-dependent budgets are not assumed.
def budget (τW : ℝ) (j : Slot) (t : ℝ) : Prop :=
  j.e = 1 ∧ τW ≤ duration j ∧ t = duration j

theorem fullBudget (τW τB : ℝ) (j : Slot) (t : ℝ)
    (h : budget τW j t) (d : effective τB j) : t = j.D + τB := by
  rw [h.2.2, d.1, h.1, one_mul, sub_add_cancel]

theorem toM3 :
    schedule ⟨0,6,1,1⟩ ⟨7,8,0,0⟩ ∧
    budget 2 ⟨0,6,1,1⟩ 6 ∧ ¬ budget 2 ⟨0,6,1,1⟩ 1 ∧
    ¬ ∃ t, budget 2 ⟨7,8,0,0⟩ t := by
  norm_num [schedule, boundaries, budget, duration]

-- Lines 210–214,309–310. Each mask is the geometric hit predicate returned
-- for one visited slot. No positivity test for a cell's severity is used.
variable {U : Type}
def eligible (units processed : U → Prop) (u : U) := units u ∧ ¬processed u
def geometric {I : Type} (pos : U → ℝ) (η lo hi : I → ℝ) (u : U) :=
  ∃ i, η i = 1 ∧ lo i ≤ pos u ∧ pos u ≤ hi i

def remaining (E : U → Prop) : List (U → Prop) → U → Prop
  | [] => E
  | g :: gs => remaining (fun u => E u ∧ ¬g u) gs

theorem afterSlots (E : U → Prop) (masks : List (U → Prop)) (u : U) :
    remaining E masks u ↔ E u ∧ ∀ g ∈ masks, ¬g u := by
  induction masks generalizing E with
  | nil => simp [remaining]
  | cons g gs ih => simp [remaining, ih, and_assoc]

def closeRound (P E : U → Prop) (masks : List (U → Prop)) (u : U) :=
  P u ∨ (E u ∧ ¬remaining E masks u)

theorem finalCoverage (P E : U → Prop) (masks : List (U → Prop)) (u : U) :
    closeRound P E masks u ↔ P u ∨ (E u ∧ ∃ g ∈ masks, g u) := by
  unfold closeRound
  rw [afterSlots]
  by_cases h : E u <;> simp [h]

-- Lines 319–324,337–346. Given the computed ratio and extra time, and a
-- predicate for feasibility at the next workload, no optional iteration cap.
def retry (E : U → Prop) (ok : ℝ → Prop) (ψ κ extra w next : ℝ) (C : U → Prop) :=
  κ * extra < ψ ∧ ok (w + extra) ∧ next = w + extra ∧ C = E

theorem reset (E : U → Prop) (ok : ℝ → Prop) (ψ κ extra w next : ℝ)
    (C : U → Prop) (h : retry E ok ψ κ extra w next C)
    (masks : List (U → Prop)) (u : U) :
    next = w + extra ∧ (remaining C masks u ↔ E u ∧ ∀ g ∈ masks, ¬g u) := by
  rw [h.2.2.2]
  exact ⟨h.2.2.1, afterSlots E masks u⟩

theorem stop (E : U → Prop) (ok : ℝ → Prop) (ψ κ extra w : ℝ) :
    (¬ ∃ next C, retry E ok ψ κ extra w next C) ↔
      ψ ≤ κ * extra ∨ ¬ok (w + extra) := by
  constructor
  · intro h
    by_cases trigger : κ * extra < ψ
    · exact Or.inr fun feasible => h ⟨w+extra,E,trigger,feasible,rfl,rfl⟩
    · exact Or.inl (le_of_not_gt trigger)
  · rintro h ⟨_,_,ht,hf,_,_⟩
    exact h.elim (fun le => (not_lt.mpr le) ht) (fun no => no hf)

end
end Layers478

#print axioms Layers478.currentOnly
#print axioms Layers478.extraDuration
#print axioms Layers478.repairExact
#print axioms Layers478.disabled
#print axioms Layers478.feasibilityChanges
#print axioms Layers478.fullBudget
#print axioms Layers478.toM3
#print axioms Layers478.afterSlots
#print axioms Layers478.finalCoverage
#print axioms Layers478.reset
#print axioms Layers478.stop

noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Gap
open RenewalMaintenance Layers478
abbrev P : Parameter := ⟨1,1,1,1,1,0,0⟩
def D : Input P where
 component := fun _ => 0
 initial := fun _ => 1
 position := fun _ => 1
 renewed := fun _ => 0
 natural := fun _ => 0
 extra := fun _ => 0
 reference := fun _ => 1
 limit := fun _ => 1
 renewalCost := fun _ => 1
 slow := 1/2
 fast := 1/2
 eta := 1/2
 costScale := 1
 crew := 1
 boundary := fun t => 6 * t.val
 traffic := fun _ => 1
 minSlot := 1
 timeGap := 1
 setup := 5
 slotFee := 1
 slotWeight := 1
 trackMin := 0
 trackMax := 2
 minLength := 1
 maxLength := 1
 geometryGap := 1
 onSpeed := 1
 offSpeed := 1
 startTime := 0
 stopTime := 6
 reward := 1
 feedback := 1

def slots : Fin 2 → Span := fun j => if j.val=0 then ⟨0,6⟩ else ⟨7,8⟩
theorem admitted : (model P).accepts D ∧ externalInputs P D 2 1 1 1 := by
  norm_num [model,D,P,C,U,RenewalMaintenance.Slot,externalInputs,Fin.forall_fin_succ]
theorem fullRowSet : feasibleRows P D 2 1 1 1 slots := by
  norm_num [feasibleRows,slots,D,P,Fin.forall_fin_succ,Fin.sum_univ_two]
theorem incompatible :
  (∃ v, submittedPairs P D 2 1 1 1 slots v) ∧
   ¬ ∃ a b, schedule a b ∧ linear 5 11 a ∧ linear 5 11 b :=
  ⟨⟨_,slots,fullRowSet,rfl,rfl⟩,feasibilityChanges.2⟩
/-- The public middle level does not require an active block to have
duration at least setup, if its negative contribution can be offset.
The AST requires each contribution to be nonnegative. -/
abbrev Q : Parameter := { P with extraSlots := 1 }
def A : Input Q where
 component := fun _ => 0
 initial := fun _ => 1
 position := fun _ => 1
 renewed := fun _ => 0
 natural := fun _ => 0
 extra := fun _ => 0
 reference := fun _ => 1
 limit := fun _ => 1
 renewalCost := fun _ => 1
 slow := 1/2
 fast := 1/2
 eta := 1/2
 costScale := 1
 crew := 1
 boundary := fun t => 7 * t.val
 traffic := fun _ => 1
 minSlot := 1
 timeGap := 1
 setup := 3
 slotFee := 1
 slotWeight := 1
 trackMin := 0
 trackMax := 2
 minLength := 1
 maxLength := 1
 geometryGap := 1
 onSpeed := 1
 offSpeed := 1
 startTime := 0
 stopTime := 14
 reward := 1
 feedback := 1
theorem middleSeparation :
 (model Q).accepts A ∧ externalInputs Q A 2 1 1 1 ∧
 midOK A 1 slots ∧ ¬ ∃ v, submittedPairs Q A 2 1 1 1 slots v := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [model,A,Q,P,C,U,RenewalMaintenance.Slot,Fin.forall_fin_succ]
  · norm_num [externalInputs,A,Q,P,Fin.forall_fin_succ]
  · have hsum (g : RenewalMaintenance.Slot Q → ℝ) : (∑ j, g j) = g 0 + g 1 := Fin.sum_univ_two g
    norm_num [midOK,lineEnd,A,Q,P,slots,RenewalMaintenance.Slot,Fin.forall_fin_succ,hsum]
  · rintro ⟨v,x,h,he,_⟩
    change x=slots at he
    subst x
    have hn := h.2.2.1 1
    norm_num [A,slots,Q,P] at hn
end Gap
#print axioms Gap.middleSeparation
#print axioms Gap.admitted
#print axioms Gap.fullRowSet
#print axioms Gap.incompatible

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ w a b y, externalInputs p d (p.extraSlots+1) w a b ∧ RenewalMaintenance.midOK d w y ∧ ¬ ∃ v, submittedPairs p d (p.extraSlots+1) w a b y v :=
  ⟨Gap.Q,Gap.A,Gap.middleSeparation.1,1,1,1,Gap.slots,Gap.middleSeparation.2⟩
#print axioms extensionWitness
