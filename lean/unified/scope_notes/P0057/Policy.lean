import Source
import PlanGraph
import Mathlib.Tactic.Linarith

namespace Policy57
open WholeReference
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p : Parameter}

def bit (b : Bool) : ℝ := if b then 1 else 0

def past {A : Type} (initial : A) (x : T p → A) (t : T p) (k : Nat) : A :=
  if hk : k ≤ t.val then x ⟨t.val - k, by have := t.isLt; omega⟩ else initial

def recent (x : T p → Bool) (t : T p) (k : Nat) : ℝ :=
  ∑ h : T p, if h.val ≤ t.val ∧ t.val < h.val + k then bit (x h) else 0

section
attribute [local instance] Classical.propDecidable

def status (d : Input p) (x : Decision p) (i : ℤ) : ℝ :=
  if i ≤ 0 then bit d.prevOn else
    ∑ j : T p, if (j.val.succ : ℤ) = i then bit (x.online j) else 0

def level (d : Input p) (x : Decision p) (i : ℕ) : ℝ :=
  if i = 0 then d.initialOutput else
    ∑ j : T p, if j.val.succ = i then x.output j else 0

def win (x : T p → Bool) (t : T p) (k : Nat) : ℝ :=
  ∑ h : T p, if h.val ≤ t.val ∧ t.val < h.val + k then bit (x h) else 0
end

theorem statusLaw (d : Input p) (x : Decision p) (t : T p) (k : Nat) :
    status d x ((t.val.succ:ℤ) - (k:ℤ)) = bit (past d.prevOn x.online t k) := by
  unfold status past
  by_cases hk : k ≤ t.val
  · rw [dif_pos hk, if_neg (by omega : ¬ (t.val.succ : ℤ) - (k:ℤ) ≤ 0)]
    let j : T p := ⟨t.val - k,by have := t.isLt; omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · have he : (j.val.succ : ℤ) = (t.val.succ : ℤ) - (k:ℤ) := by dsimp [j]; omega
      rw [if_pos he]
    · intro i _ hij
      apply if_neg
      intro he
      exact hij (Fin.ext (by dsimp [j]; omega))
  · rw [dif_neg hk,if_pos (by omega : (t.val.succ : ℤ) - (k:ℤ) ≤ 0)]

theorem previous (d : Input p) (x : Decision p) (t : T p) :
    status d x t.val = bit (past d.prevOn x.online t 1) := by
  simpa using statusLaw d x t 1

theorem levelLaw (d : Input p) (x : Decision p) (t : T p) :
    level d x t.val = past d.initialOutput x.output t 1 := by
  unfold level past
  by_cases hk : 1 ≤ t.val
  · rw [dif_pos hk,if_neg (by omega : ¬ t.val = 0)]
    let j : T p := ⟨t.val-1,by have := t.isLt; omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · have he : j.val.succ = t.val := by dsimp [j]; omega
      rw [if_pos he]
    · intro i _ hij
      apply if_neg
      intro he
      exact hij (Fin.ext (by dsimp [j]; omega))
  · rw [dif_neg hk,if_pos (by omega : t.val = 0)]

theorem window (x : T p → Bool) (t : T p) (k : Nat) :
    win x t k = recent x t k := by
  unfold win recent
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : h.val ≤ t.val ∧ t.val < h.val + k
  · rw [if_pos hh]
  · rw [if_neg hh]

def common (d : Input p) (x : Decision p) : Prop :=
  (∑ t, x.output t) ≤ d.fuelLimit ∧ ∀ t,
    let a := bit (x.online t)
    let ap := bit (past d.prevOn x.online t 1)
    let xp := past d.initialOutput x.output t 1
    recent x.startup t d.upTime ≤ a ∧
    recent x.startup t d.downTime ≤ 1 - bit (past d.prevOn x.online t d.downTime) ∧
    a - ap ≤ bit (x.startup t) ∧
    d.low*a ≤ x.output t ∧ x.output t ≤ d.high*a ∧
    x.output t - xp ≤ d.normalRamp*ap + d.switchRamp*(1-ap) ∧
    xp - x.output t ≤ d.normalRamp*a + d.switchRamp*(1-a) ∧
    0 ≤ x.output t

def generated (d : Input p) (x : Decision p) : Prop :=
  (∀ t, 0 ≤ x.output t) ∧
  (∀ t, bit (x.online t) - status d x t.val ≤ bit (x.startup t)) ∧
  (∀ t, win x.startup t d.upTime ≤ bit (x.online t)) ∧
  (∀ t, win x.startup t d.downTime ≤ 1 - status d x ((t.val.succ:ℤ) - (d.downTime:ℤ))) ∧
  (∀ t, d.low*bit (x.online t) ≤ x.output t ∧ x.output t ≤ d.high*bit (x.online t)) ∧
  (∀ t, x.output t - level d x t.val ≤
    d.normalRamp * status d x t.val + d.switchRamp*(1 - status d x t.val) ∧
    level d x t.val - x.output t ≤
    d.normalRamp * bit (x.online t) + d.switchRamp*(1-bit (x.online t))) ∧
  (∑ t, x.output t) ≤ d.fuelLimit

theorem exactFeasibility (d : Input p) (x : Decision p) :
    (submitted p).feasible d x ↔ generated d x := by rfl

theorem candidateIff (d : Input p) (x : Decision p) :
    (submitted p).feasible d x ↔ common d x := by
  rw [exactFeasibility]
  simp only [generated,previous,statusLaw,window,levelLaw]
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg⟩
    exact ⟨hg, fun t => ⟨hc t,hd t,hb t,(he t).1,(he t).2,(hf t).1,(hf t).2,ha t⟩⟩
  · rintro ⟨hg,h⟩
    exact ⟨fun t => (h t).2.2.2.2.2.2.2,fun t => (h t).2.2.1,fun t => (h t).1,
      fun t => (h t).2.1,fun t => ⟨(h t).2.2.2.1,(h t).2.2.2.2.1⟩,
      fun t => ⟨(h t).2.2.2.2.2.1,(h t).2.2.2.2.2.2.1⟩,hg⟩

theorem within {d : Input p} (hd : sourceData p d) {x : Decision p}
    (h : common d x) (t : T p) :
    d.breakMW t 0 ≤ x.output t ∧ x.output t ≤ d.breakMW t (Fin.last (p.pieces t)) := by
  have hz := (hd.2.2.2.2 t).1 0
  have hhi := hd.2.2.1 t
  have hb : bit (x.online t) ≤ 1 := by unfold bit; split <;> norm_num
  rw [hz.2.2 rfl]
  exact ⟨(h.2 t).2.2.2.2.2.2.2,((h.2 t).2.2.2.2.1.trans
    (mul_le_of_le_one_right (hhi.1.trans hhi.2.1) hb)).trans hhi.2.2⟩
end
end Policy57
#print axioms Policy57.statusLaw
#print axioms Policy57.levelLaw
#print axioms Policy57.exactFeasibility
#print axioms Policy57.candidateIff
#print axioms Policy57.within
