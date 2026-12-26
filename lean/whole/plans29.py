"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0001 = (r"""
open scoped BigOperators
open WholeReference
namespace Clinic
private def peak {n : Nat} (f : Fin n → Nat) : Nat :=
  Classical.epsilon (fun m : Nat => (∃ i, m = f i) ∧ ∀ i, f i ≤ m)
theorem peakReal {n : Nat} (f : Fin n → Nat) (hn : 0 < n) :
    sSup (Set.range (fun i => (f i : ℝ))) = (peak f : ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  have h : (∃ j, peak f = f j) ∧ ∀ j, f j ≤ peak f := by
    exact Classical.epsilon_spec (p := fun m : Nat => (∃ j, m = f j) ∧ ∀ j, f j ≤ m)
        ⟨f i, ⟨i,rfl⟩, fun j => hi j (Finset.mem_univ j)⟩
  have hmax : IsGreatest (Set.range (fun j => (f j : ℝ))) (↑(peak f)) := by
    obtain ⟨j,hj⟩ := h.1
    refine ⟨⟨j,by simp [hj]⟩, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact Nat.cast_le.mpr (h.2 k)
  exact hmax.csSup_eq

theorem big {p : Parameter} (d : Input p) (hn : 0 < p.scenarios) :
    max (1 : ℝ) (sSup (Set.range (fun i => (d.normal i : ℝ))) +
      sSup (Set.range (fun s => ∑ k, ∑ n, (d.duration s k n : ℝ)))) =
      ((max 1 (peak d.normal + peak (fun s => ∑ k, ∑ n, d.duration s k n)) : Nat) : ℝ) := by
  rw [peakReal d.normal (Nat.succ_pos _)]
  simp only [← Nat.cast_sum]
  rw [peakReal (fun s => ∑ k, ∑ n, d.duration s k n) hn]
  simp only [Nat.cast_max, Nat.cast_one, Nat.cast_add]

theorem cast (b : Bool) :
    ((↑(if b = true then 1 else 0 : ℕ)) : ℝ) = (if b then 1 else 0) := by
  cases b <;> simp
end Clinic
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [submitted, ge_iff_le, Clinic.cast, Clinic.big d hd.1]
        ortopia_from hx
      · change _ * _ = _ / _
        rw [one_div, mul_comm, div_eq_mul_inv]
    · intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [submitted, ge_iff_le, Clinic.cast, Clinic.big d hd.1] at hx
        ortopia_from hx
      · symm
        change _ * _ = _ / _
        rw [one_div, mul_comm, div_eq_mul_inv]
""")

_P0009 = (r"""
namespace RootCost
open WholeReference
abbrev size : Parameter := ⟨0,1,0,0⟩
def d : Input size where
  parent := fun _ => none
  conditionalProb := fun _ => 1
  initialStock := fun _ => 0
  initialCapacity := fun _ => 0
  holding := fun _ => 0
  productionCost := fun _ _ => 0
  freight := fun _ _ _ => 0
  shortageCost := fun _ => -1
  activateCost := fun _ => 0
  demand := fun _ _ => 1
  expansion := fun _ _ => 0
def x : Plan size where
  inventory := fun _ _ => 0
  capacity := fun _ _ => 0
  production := fun _ _ => 0
  shipment := fun _ _ _ => 0
  shortage := fun _ _ => 1
  activated := fun _ _ => false
theorem valid : (gold size).accepts d := by
  refine ⟨rfl, fun i hi => False.elim (hi (Fin.eq_zero i)), ?_⟩
  simp [d]
theorem feasible : (gold size).feasible d x := by
  simp [gold,WholeReference.model,x,d,size,N,I,J,L]
theorem value : (gold size).value d x = -1 := by
  simp [gold,WholeReference.model,x,d,size,N,I,J,L]
  rfl
end RootCost
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold RootCost.size) (b := submitted RootCost.size)
      RootCost.d RootCost.x RootCost.valid RootCost.feasible ?_ (h _)
    rintro ⟨y,hy,_,hv⟩
    have nonneg := hy.1.2.2.2 (0 : Fin 1)
    change (0:ℝ) ≤ y.2 (0:Fin 1) at nonneg
    rw [RootCost.value] at hv
    simp [submitted,RootCost.d,RootCost.size] at hv
    rw [hv] at nonneg
    norm_num at nonneg
""")

_P0010 = (r"""
namespace Courier
open scoped BigOperators
open WholeReference
def upper {p : Parameter} (d : Input p) : ℝ :=
  if p.jobs = 0 then 0 else Classical.epsilon (fun v : ℝ => (∃ a, v = d.latest a) ∧ ∀ a, d.latest a ≤ v)
def boundary {p : Parameter} (d : Input p) (v : ℝ) :=
  0 ≤ v ∧ (∀ a, d.latest a ≤ v) ∧ (v = 0 ∨ ∃ a, v = d.latest a)
theorem bound {p : Parameter} (d : Input p) (hd : (gold p).accepts d) :
    boundary d (upper d) := by
  unfold upper
  split
  · next hz =>
      refine ⟨le_rfl, fun a => False.elim ?_, .inl rfl⟩
      have := a.isLt
      omega
  · next hz =>
      obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ d.latest
        ⟨⟨0,Nat.pos_of_ne_zero hz⟩, Finset.mem_univ _⟩
      have hm := Classical.epsilon_spec (p := fun v : ℝ => (∃ a, v = d.latest a) ∧ ∀ a, d.latest a ≤ v)
          ⟨d.latest a, ⟨a,rfl⟩, fun i => ha i (Finset.mem_univ i)⟩
      exact ⟨(hd.2.2.2.1 a).2.trans (hm.2 a),hm.2,.inr hm.1⟩
theorem unique {p : Parameter} (d : Input p) {a b : ℝ} (x : boundary d a) (y : boundary d b) : a = b := by
  have small : ∀ u v, boundary d u → boundary d v → u ≤ v := by
    intro u v hu hv
    rcases hu.2.2 with rfl | ⟨j,rfl⟩
    · exact hv.1
    · exact hv.2.1 j
  exact le_antisymm (small _ _ x y) (small _ _ y x)
theorem drive {n : ℕ} (len : Fin n → ℝ) (cost b : Option (Fin n) → Option (Fin n) → ℝ) :
    (∑ i, ∑ j, (i.elim 0 len + cost i j)*b i j) =
    (∑ i, ∑ j, cost i j * b i j) + ∑ i, len i * ∑ j, b (some i) j := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Fintype.sum_option]
  simp [Finset.mul_sum, mul_add]
theorem switch (x y : Prop) [Decidable x] [Decidable y] (a b : ℝ) :
    (if x ∧ y then a else b) = (if y ∧ x then a else b) := by by_cases h : x <;> simp [h]
end Courier
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨(x, Courier.upper d), ⟨Courier.bound d hd, ?_⟩, rfl, ?_⟩
      · simp only [gold, WholeReference.model, submitted] at hx ⊢
        ortopia_open hx [accepted, pair, bit]
        simp only [Bool.not_eq_true, Courier.drive] at hx ⊢
        simp only [ge_iff_le, and_assoc, Courier.switch, Option.forall,
          Option.some.injEq, ne_eq, eq_comm, not_false_eq_true, true_implies,
          Option.elim, add_assoc, Courier.drive] at hx ⊢
        ortopia_from hx
      · simp only [gold, WholeReference.model, submitted]
        ortopia_open hx [accepted, bit]
        simp only [Courier.switch, mul_comm]
    · intro d hd x hx
      change GPlan p × ℝ at x
      obtain ⟨x,m⟩ := x
      have eq : m = Courier.upper d := Courier.unique d hx.1 (Courier.bound d hd)
      subst m
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [gold, WholeReference.model, submitted] at hx ⊢
        ortopia_open hx [accepted, pair, bit]
        simp only [Bool.not_eq_true, Courier.drive] at hx ⊢
        simp only [ge_iff_le, and_assoc, Courier.switch, Option.forall,
          Option.some.injEq, ne_eq, eq_comm, not_false_eq_true, true_implies,
          Option.elim, add_assoc, Courier.drive] at hx ⊢
        ortopia_from hx
      · simp only [gold, WholeReference.model, submitted]
        ortopia_open hx [accepted, bit]
        simp only [Courier.switch, mul_comm]
""")

_P0035 = (r"""
namespace PeriodWindow
theorem last {n : Nat} (j : Fin n) : (j.val : ℝ) ≤ (n : ℝ) - 1 := by
  have h : j.val + 1 ≤ n := j.isLt
  exact le_sub_iff_add_le.mpr (by exact_mod_cast h)
theorem splitCost (p : Prop) [Decidable p] (u v : ℝ) :
    (if p then u + v else 0) = (if p then u else 0) + (if p then v else 0) := by
  by_cases hp : p <;> simp [hp]
theorem splitNeg (p : Prop) [Decidable p] (u : ℝ) :
    (if p then -u else 0) = -(if p then u else 0) := by
  by_cases hp : p <;> simp [hp]
end PeriodWindow
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      simp only [gold, WholeReference.model, submitted] at hx ⊢
      ortopia_open hx [nonnegative, prefixNet, terminalNet, segmentSum, endSum]
      simp only [Finset.mul_sum, mul_ite, mul_zero, le_min_iff, PeriodWindow.last, true_and, Nat.cast_le] at hx ⊢
      simp only [ge_iff_le, gt_iff_lt, one_mul, neg_one_mul, neg_mul, le_min_iff,
        PeriodWindow.last, Nat.cast_le, Fin.le_def, true_and, sub_eq_add_neg,
        PeriodWindow.splitCost, PeriodWindow.splitNeg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum, mul_ite, mul_zero] at hx ⊢
      ortopia_from hx
""")

_P0036 = (r"""
namespace Retention
open WholeReference
open scoped BigOperators
theorem complement {n : Nat} (f : Fin n → ℝ) (penalty : ℝ) (risk : ℝ) :
    ((∑ j, (1 - f j)) + penalty ≤ (n:ℝ)*risk) ↔
    ((n:ℝ) - (n:ℝ)*risk + penalty ≤ ∑ j, f j) := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ _ : Fin n, (1 : ℝ)) = n := by simp
  rw [h]
  constructor <;> intro h' <;> linarith
theorem total {p : Parameter} (d : Input p) (x : Plan p) (h : (gold p).feasible d x) :
    ∀ i, (∑ l, d.resource i l * x.purchase l) ≤ 1 * d.capacity i := by
  intro i
  have c := h.2.2.2 (0 : J p)
  have hs := c.2.2.1 i
  have ho := c.2.2.2.1 i
  have he := c.2.2.2.2.1
  let z : ℝ := if x.keep 0 then 1 else 0
  change (∑ l, d.resource i l * x.selectedPart 0 l) ≤ d.capacity i*z at hs
  change (∑ l, d.resource i l * x.otherPart 0 l) ≤ d.capacity i*(1-z) at ho
  simp only [he, mul_add, Finset.sum_add_distrib]
  linarith
end Retention
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      have hp := Retention.total d x hx
      simp only [gold, WholeReference.model, submitted] at hx ⊢
      ortopia_open hx [bit, dot, inPoly, lhs, rhs, keepsEnough, riskRow]
      simp only [WholeReference.J, Retention.complement, ge_iff_le, gt_iff_lt] at hx ⊢
      simp only [mul_comm] at hx hp ⊢
      have h := And.intro hp hx
      ortopia_from h
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      simp only [gold, WholeReference.model, submitted] at hx ⊢
      ortopia_open hx [bit, dot, inPoly, lhs, rhs, keepsEnough, riskRow]
      simp only [WholeReference.J, Retention.complement, ge_iff_le, gt_iff_lt] at hx ⊢
      simp only [mul_comm] at hx ⊢
      ortopia_from hx
""")

_P0055 = (r"""
namespace ChargeTime
open WholeReference
abbrev size : Parameter := ⟨0,1,1,1,1,0⟩
def d : Input size where
  fromDepot := fun _ => (0:Fin 1)
  toDepot := fun _ => (0:Fin 1)
  physicalStation := fun _ => 0
  distance := fun _ _ => 0
  transit := fun _ _ => 0
  consumption := fun _ _ => 0
  loadChange := fun _ => 0
  early := fun _ => 0
  late := fun _ => 0
  service := fun _ => -1
  rideLimit := fun _ => 0
  priceBoundary := fun _ => 0
  slope := fun _ => 0
  intercept := fun _ => 0
  distanceRate := 0
  rideRate := 0
  chargeRate := 0
  capacity := 0
  batteryCapacity := 0
  initialBattery := 0
  reserve := 0
  bigM := 1
def x : Plan size where
  drive := fun _ _ _ => false
  time := fun _ _ => 0
  load := fun _ _ => 0
  battery := fun _ _ => 0
  excessRide := fun _ => 0
  charging := fun _ _ _ => -1
  period := fun _ _ _ _ => false
  contribution := fun _ _ _ _ => 0
theorem valid : (gold size).accepts d :=
  ⟨zero_lt_one,le_rfl,le_rfl,fun _ => rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
end ChargeTime
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold ChargeTime.size) (b := submitted ChargeTime.size)
      ChargeTime.d ChargeTime.x ChargeTime.valid ?_ ?_ (h _)
    · simp [submitted, ChargeTime.d, ChargeTime.x, ChargeTime.size] <;> norm_num
    · rintro ⟨y,hy,hp,_⟩
      change y = ChargeTime.x at hp
      subst y
      have ha := ((hy.2.2.1 (0:Fin 1) (0:Fin 1)).2.2.2.2 false).1
      change (0 : ℝ) ≤ -1 at ha
      norm_num at ha
""")

_P0057 = (r"""
open scoped BigOperators
namespace DispatchCurve
open WholeReference
abbrev size : Parameter := ⟨1, fun _ => 1⟩
def input : Input size where
  prevOn := false
  initialOutput := 0
  upTime := 0
  downTime := 0
  low := 0
  high := 1
  normalRamp := 1
  switchRamp := 1
  fuelLimit := 1
  length := 1
  startupCost := 0
  shutdownCost := 0
  fixedCost := fun _ => 0
  price := fun _ => 0
  breakMW := fun _ k => if k.val = 0 then 1 else 2
  breakCost := fun _ _ => 0
def x : Raw size := ⟨⟨fun _ => false, fun _ => false, fun _ => 0⟩, fun _ => 0⟩
theorem valid : (gold size).accepts input := by
  refine ⟨zero_lt_one, fun t => ⟨Nat.zero_lt_succ _, fun k => ?_⟩⟩
  have hk : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  simp [input, hk]
theorem feasible : (gold size).feasible input x := by
  constructor
  · change (∑ _ : Fin 1, (0 : ℝ)) ≤ 1
    simp
  · intro t
    have ht : t = (0 : Fin 1) := Fin.eq_zero t
    subst t

    refine ⟨le_of_eq ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl, 0, ?_, ?_⟩
    · change (∑ j : Fin 1, if j.val ≤ 0 ∧ (0 : Nat) < j.val + 0 then (0 : ℝ) else 0) = 0
      simp
    · change (∑ j : Fin 1, if j.val ≤ 0 ∧ (0 : Nat) < j.val + 0 then (0 : ℝ) else 0) ≤ 1-0
      simp
    · change (0:ℝ) - 0 ≤ 0
      simp
    · change (0:ℝ) * 0 ≤ 0
      simp
    · change (0:ℝ) ≤ 1 * 0
      simp
    · change (0:ℝ) - 0 ≤ 1*0 + 1*(1-0)
      simp
    · change (0:ℝ) - 0 ≤ 1*0 + 1*(1-0)
      simp
    · refine ⟨(0:Fin 1), -1, .inl rfl, .inl rfl, ?_, ?_⟩ <;> norm_num [input, x]
    · change (0:ℝ) = 1 * 0
      simp
end DispatchCurve
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold DispatchCurve.size) (b := submitted DispatchCurve.size)
      DispatchCurve.input DispatchCurve.x DispatchCurve.valid DispatchCurve.feasible ?_ (h _)
    rintro ⟨y,hy,hp,_⟩
    change y.1 = DispatchCurve.x.toDecision at hp
    have last := hy.2.2.2.2.2.2.2.2 (0 : Fin 1)
    obtain ⟨k,hk,_⟩ := last
    rw [hp] at hk
    have hv : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
    simp [DispatchCurve.input, DispatchCurve.x, hv] at hk
    exact (not_le.mpr zero_lt_one) hk
""")

_PROOFS = {
    "P0001": _P0001,
    "P0009": _P0009,
    "P0010": _P0010,
    "P0035": _P0035,
    "P0036": _P0036,
    "P0055": _P0055,
    "P0057": _P0057,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

