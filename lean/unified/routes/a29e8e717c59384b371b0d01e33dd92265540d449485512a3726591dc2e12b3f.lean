import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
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

open scoped BigOperators
namespace OrtopiaCharging
open WholeReference
abbrev bit (b : Bool) : ℝ := if b = true then 1 else 0
theorem bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

/-- Clipping successive nonnegative charges to the unused capacity gives
    the same total as clipping the whole block once. -/
theorem truncate {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (r : ℝ) (hr : 0 ≤ r) :
    (∑ i, min (a i) (max (r - ∑ j, if j.val < i.val then a j else 0) 0)) =
      min r (∑ i, a i) := by
  induction m with
  | zero => simp [min_eq_right hr]
  | succ m ih =>
    let b (i : Fin m) := a i.castSucc
    have h0 (i : Fin m) : (∑ j, if j.val < i.castSucc.val then a j else 0) =
        ∑ j, if j.val < i.val then b j else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [b, not_lt_of_ge (Nat.le_of_lt i.isLt)]
    have h1 : (∑ j, if j.val < (Fin.last m).val then a j else 0) = ∑ i, b i := by
      rw [Fin.sum_univ_castSucc]
      simp [b, Fin.isLt]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc a, h1]
    simp_rw [h0]
    change (∑ i, min (b i) (max (r - ∑ j, if j.val < i.val then b j else 0) 0)) +
      min (a (Fin.last m)) (max (r - ∑ i, b i) 0) = min r ((∑ i, b i) + a (Fin.last m))
    rw [ih b (fun i => ha i.castSucc)]
    have hl := ha (Fin.last m)
    rcases le_total r (∑ i, b i) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), min_eq_right hl, add_zero,
        min_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      rcases le_total (a (Fin.last m)) (r - ∑ i, b i) with ht|ht
      · rw [min_eq_left ht, min_eq_right (by linarith)]
      · rw [min_eq_right ht, min_eq_left (by linarith)]
        linarith

def previous {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then c else ∑ j, if j.val + 1 = i.val then f j else 0
theorem prevSucc {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i j : Fin n) (h : j.val + 1 = i.val) :
    previous c f i = f j := by
  have aux (u : Fin n) : u.val + 1 = i.val ↔ u = j :=
    ⟨fun he => Fin.ext (Nat.add_right_cancel (he.trans h.symm)), by rintro rfl; exact h⟩
  unfold previous
  rw [if_neg (by omega)]
  simp_rw [aux]
  simp
theorem initialOrPrev {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i : Fin n) (loss q : ℝ) :
    q = previous c f i - loss ↔
      (i.val = 0 → q = c - loss) ∧ (∀ j, j.val + 1 = i.val → q = f j - loss) := by
  constructor
  · rintro rfl
    exact ⟨fun h => by simp [previous,h], fun j h => by rw [prevSucc c f i j h]⟩
  · intro h
    by_cases hi : i.val = 0
    · simpa [previous,hi] using h.1 hi
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
      rw [prevSucc c f i j hj]
      exact h.2 j hj

theorem tracePlan {n m : ℕ} (cap : ℝ) (arrival departure loss : Fin n → ℝ)
    (charge : Fin n → Fin m → ℝ) (hc : ∀ i w, 0 ≤ charge i w)
    (ha : ∀ i, arrival i = previous cap departure i - loss i)
    (hd : ∀ i, departure i = arrival i + ∑ w, charge i w)
    (hu : ∀ i, departure i ≤ cap)
    (e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i ∧ e i ≤ loss i) :
    ∃ f : Fin n → ℝ, ∀ i,
      let y := previous cap f i - e i
      let step := fun w => min (charge i w)
        (max (cap - y - ∑ l, if l.val < w.val then charge i l else 0) 0)
      f i = y + ∑ w, step w ∧ arrival i ≤ y ∧ y ≤ f i ∧
        (departure i ≤ f i ∧ f i ≤ cap) ∧ ∀ w, 0 ≤ step w ∧ step w ≤ charge i w := by
  let state : ℕ → ℝ := Nat.rec cap (fun j prev =>
    if h : j < n then min cap (prev - e ⟨j,h⟩ + ∑ w, charge ⟨j,h⟩ w) else prev)
  let f (i : Fin n) := state (i.val+1)
  have step (i : Fin n) : f i = min cap (state i.val - e i + ∑ w, charge i w) := by
    change (if h : i.val < n then min cap
        (state i.val - e ⟨i.val,h⟩ + ∑ w, charge ⟨i.val,h⟩ w) else state i.val) = _
    rw [dif_pos i.isLt]
  have inv : ∀ j, j ≤ n → state j ≤ cap ∧ ∀ i : Fin n, i.val + 1 = j → departure i ≤ state j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨le_rfl, fun i h => by omega⟩
    | succ j ih =>
      intro hj
      let i : Fin n := ⟨j, hj⟩
      have hstep : state (j+1) = min cap (state j - e i + ∑ w, charge i w) := step i
      rw [hstep]
      refine ⟨min_le_left .., ?_⟩
      intro v hv
      have eq : v = i := Fin.ext (Nat.add_right_cancel hv)
      subst v
      refine le_min (hu i) ?_
      rw [hd i,ha i]
      apply add_le_add _ le_rfl
      apply sub_le_sub _ (he i).2
      by_cases hz : j = 0
      · simp [previous,i,hz,state]
      · let k : Fin n := ⟨j-1, by omega⟩
        have hk : k.val + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
        rw [prevSucc cap departure i k hk]
        exact (ih (by omega)).2 k hk
  refine ⟨f, ?_⟩
  intro i
  have prev : previous cap f i = state i.val := by
    by_cases hz : i.val = 0
    · simp [previous,hz,state]
    · let k : Fin n := ⟨i.val-1, by omega⟩
      have hk : k.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
      rw [prevSucc cap f i k hk]
      exact congrArg state hk
  have init : previous cap departure i ≤ state i.val := by
    by_cases hz : i.val = 0
    · simp [previous,hz,state]
    · let k : Fin n := ⟨i.val-1, by omega⟩
      have hk : k.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
      rw [prevSucc cap departure i k hk]
      exact (inv _ (Nat.le_of_lt i.isLt)).2 k hk
  have htop := (inv _ (Nat.le_of_lt i.isLt)).1
  have hroom : 0 ≤ cap - (state i.val - e i) := by linarith [(he i).1]
  have hsum : 0 ≤ ∑ w, charge i w := Finset.sum_nonneg (fun w _ => hc i w)
  dsimp only
  rw [prev]
  refine ⟨?_, ?_, ?_, ⟨(inv (i.val+1) i.isLt).2 i rfl, (inv (i.val+1) i.isLt).1⟩, ?_⟩
  · rw [truncate (charge i) (hc i) _ hroom, step]
    rw [min_def, min_def]
    split_ifs <;> linarith
  · rw [ha]
    exact sub_le_sub init (he i).2
  · rw [step]
    exact le_min (by linarith) (by linarith)
  · intro w
    exact ⟨le_min (hc i w) (le_max_right ..), min_le_left ..⟩

variable {p : Parameter}
theorem bitMark (b : Bool) : (if b = true then (1 : ℝ) else 0) = bit b := rfl
theorem bitOff (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> simp [bit]
theorem mulBit (b : Bool) (w : ℝ) : bit b * w = w * bit b := mul_comm _ _
theorem countMul (n : ℕ) (w : ℝ) : (n : ℝ) * w = w * (n : ℝ) := mul_comm _ _
theorem lossMul (d : Input p) (b : B p) (h : H p b) :
    d.deviation b h * min 1 (d.uncertainty (d.route b)) =
    min 1 (d.uncertainty (d.route b)) * d.deviation b h := mul_comm _ _
theorem fleetCount (d : Input p) (t : T p) :
    (∑ r, if d.serves r t = true then ∑ b, if d.route b = r then (1 : ℝ) else 0 else 0) =
      ∑ b, if d.serves (d.route b) t = true then (1 : ℝ) else 0 := by
  have sw (r : R p) : (if d.serves r t = true then ∑ b, if d.route b = r then (1 : ℝ) else 0 else 0) =
      ∑ b, if d.route b = r then (if d.serves r t = true then (1 : ℝ) else 0) else 0 := by
    cases hs : d.serves r t <;> simp [hs]
  simp_rw [sw]
  rw [Finset.sum_comm]
  simp
theorem fleetCost (g : R p → E p → ℝ) (d : Input p) :
    (∑ r, ∑ e, g r e * (∑ b, if d.route b = r then (1 : ℝ) else 0)) =
    ∑ b, ∑ e, g (d.route b) e := by
  simp only [Finset.mul_sum]
  have swap (r : R p) :
      (∑ e, ∑ b, g r e * (if d.route b = r then (1 : ℝ) else 0)) =
      ∑ b, ∑ e, g r e * (if d.route b = r then (1 : ℝ) else 0) := Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (d.route b)]
  · simp
  · intro r _ h
    simp [Ne.symm h]
  · simp

theorem foldMax (l : List ℝ) (z : ℝ) :
    z ≤ l.foldl max z ∧ ∀ a ∈ l, a ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    have h := ih (max z a)
    refine ⟨le_trans (le_max_left _ _) h.1,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 _ hm

theorem powerBound (f : C p → ℝ) (hf : ∀ i, 0 ≤ f i)
    (choose : C p → Bool) (hc : (∑ i, bit (choose i)) ≤ 1) :
    0 ≤ (∑ i, f i * bit (choose i)) ∧
      (∑ i, f i * bit (choose i)) ≤ (List.ofFn f).foldl max 0 := by
  have h := foldMax (List.ofFn f) 0
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hf i) (bit_nn _)), ?_⟩
  calc
    _ ≤ ∑ i, (List.ofFn f).foldl max 0 * bit (choose i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (bit_nn _)
      exact h.2 _ ((List.mem_ofFn f _).mpr ⟨i,rfl⟩)
    _ = (List.ofFn f).foldl max 0 * ∑ i, bit (choose i) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_of_le_one_right h.1 hc

theorem combine (P rated maxP : ℝ) (b : Bool) (h : 0 ≤ rated ∧ rated ≤ maxP) :
    (P ≤ maxP * bit b ∧ P ≤ rated) ↔ P ≤ rated * bit b := by
  cases b <;> simp [bit]
  · exact fun a => le_trans a h.1
  · exact fun a => le_trans a h.2

theorem chargeMask (w p : ℝ) (h : 0 ≤ w) :
    (if 0 < w then w * p else 0) = w * p := by
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]; simp
  · exact if_pos hh
theorem stepMask (w p z : ℝ) (h : 0 ≤ w) :
    (if 0 < w then min (w * p) (max z 0) else 0) = min (w * p) (max z 0) := by
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]; simp [min_eq_left (le_max_right z 0)]
  · exact if_pos hh
theorem costMask (w p t : ℝ) (h : 0 ≤ w) :
    (if 0 < w then t * w * p else 0) = t * w * p := by
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]; simp
  · exact if_pos hh
theorem termMask (P : Prop) [Decidable P] (w z : ℝ) (h : 0 ≤ w) (h0 : w = 0 → z = 0) :
    (if P ∧ 0 < w then z else 0) = (if P then z else 0) := by
  rcases h.eq_or_lt with hh|hh
  · simp [h0 hh.symm]
  · simp [hh]

theorem batteryCost (d : Input p) (x : Plan p) (w : E p → ℝ) :
    (∑ r, ∑ e, w e * d.batteryPrice e * (∑ b, if d.route b = r then (1 : ℝ) else 0) *
      bit (x.battery r e)) =
      ∑ b, ∑ e, bit (x.battery (d.route b) e) * d.batteryPrice e * w e := by
  rw [← fleetCost (fun r e => bit (x.battery r e) * d.batteryPrice e * w e) d]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro e _
  ac_rfl

def inactive (d : Input p) (x : Plan p) :=
  ∀ b h w, d.overlap b h w = 0 → bit (x.used b h w) = 0 ∧ x.power b h w = 0
theorem overlap {d : Input p} (hd : (gold p).accepts d) (b : B p) (h : H p b) (w : W p) :
    0 ≤ d.overlap b h w := ((hd.2.2.2.2.2.2.2.2.2.2 b).2 h).2.2.2 w |>.1
theorem rating {d : Input p} (hd : (gold p).accepts d) (c : C p) :
    0 ≤ d.powerRating c := (hd.2.2.2.2.2.2.2.2.1 c).2
theorem nonnegCap {d : Input p} (hd : (gold p).accepts d) (x : Plan p) (r : R p) :
    0 ≤ d.lowerSOC * ∑ e, d.batterySize e * bit (x.battery r e) :=
  mul_nonneg hd.2.2.2.1 (Finset.sum_nonneg (fun e _ =>
    mul_nonneg (hd.2.2.2.2.2.2.2.1 e).2 (bit_nn _)))
end OrtopiaCharging
open OrtopiaCharging

open scoped BigOperators
namespace GraphSteps

theorem accumulate {α : Type} [AddCommMonoid α] (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, x (t+1) = x t + inc t) ↔
    ∀ t, x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t
    induction t with
    | zero => simpa using start
    | succ t ih => rw [step, ih, Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0
    · intro t
      rw [h (t+1), h t, Finset.sum_range_succ, add_assoc]

theorem upto {α : Type} [AddCommMonoid α] (n : ℕ) (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, t < n → x (t+1) = x t + inc t) ↔
    ∀ t, t ≤ n → x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t ht
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [step t ht, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0 (Nat.zero_le _)
    · intro t ht
      rw [h (t+1) ht, h t (Nat.le_of_lt ht), Finset.sum_range_succ, add_assoc]

theorem leftSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldl (· + ·) z = z + l.sum := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem rightSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldr (· + ·) z = l.sum + z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

end GraphSteps


def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, (gold q).sense ≠ (submitted q).sense) (p : GParam) =>
      bad p ((h p).1)) ?_ ?_
    · intro q hc
      solve | cases hc
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
  | ortopia_try 3000000 =>
    apply Pilot.Finding.equivalent
    intro p
    have L (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) : inactive d x := by
      intro b h w he
      have a := (hx.2.2.1 b h).2.2.2.2.2.2.2.2.2.2.2 w
      have u := a.1 he
      refine ⟨by simp [bit,u], le_antisymm ?_ a.2.1⟩
      exact le_trans a.2.2.1 (by change _ * bit (x.used b h w) ≤ (0 : ℝ); simp [u,bit])
    have R (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) : inactive d x := by
      intro b h w he
      have a := hx.2.2.2.2.2.1 b h w
      have u : bit (x.used b h w) = 0 := (hx.2.2.2.2.2.2.1 b h w).2.2 (by simp [he])
      refine ⟨u, le_antisymm ?_ a.1⟩
      exact le_trans a.2 (by change bit (x.used b h w) * _ ≤ (0 : ℝ); rw [u,zero_mul])
    have V (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d) :
        (gold p).value d x = (submitted p).value d x := by
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hd [bit, fleet, annual]
      have cm (b h w) := costMask _ (x.power b h w) (d.tariff w) (overlap hd b h w)
      have bc := batteryCost d x (fun e => d.discount / (1-1/(1+d.discount)^d.batteryLife e))
      simp only [bitMark, gt_iff_lt, cm, bc, Finset.sum_add_distrib, add_assoc]
    have H (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d) (off : inactive d x) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have cm (b h w) := chargeMask _ (x.power b h w) (overlap hd b h w)
      have sm (b h w z) := stepMask _ (x.power b h w) z (overlap hd b h w)
      have tm (t b h w) := termMask (d.terminal b h = t) _ _ (overlap hd b h w)
        (fun he => (off b h w he).1)
      have pm (t b h w) := termMask (d.terminal b h = t) _ _ (overlap hd b h w)
        (fun he => (off b h w he).2)
      have em (t b h w) := termMask (d.terminal b h = t) _ (d.overlap b h w * x.power b h w)
        (overlap hd b h w) (fun he => by rw [he,zero_mul])
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hd [bit, fleet, capacity, forTerminal]
      simp only [fleetCount, bitMark, ge_iff_le, gt_iff_lt, lossMul, mulBit, countMul,
        cm, sm, tm, pm, em]
      let cap (b : WholeReference.B p) :=
        d.upperSOC * ∑ e, d.batterySize e * bit (x.battery (d.route b) e)
      let loss (b : WholeReference.B p) (h : WholeReference.H p b) :=
        d.meanUse b h + min 1 (d.uncertainty (d.route b)) * d.deviation b h
      constructor
      · rintro ⟨bat,station,leg,term⟩
        have arr (b h) : x.arrival b h = previous (cap b) (x.departure b) h - loss b h :=
          (initialOrPrev ..).mpr ⟨(leg b h).1,(leg b h).2.1⟩
        have pow (b h w) := (leg b h).2.2.2.2.2.2.2.2.2.2.2 w
        have bound (t) := powerBound (p := p) d.powerRating (rating hd) (x.install t) (station t).1
        refine ⟨bat,fun t => ⟨(station t).1,(station t).2.2⟩,arr,
          fun b h => (leg b h).2.2.2.2.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
        · intro b h
          have a := (leg b h).2.2.2.2
          exact ⟨⟨a.1,a.2.1⟩,a.2.2.1,a.2.2.2.1⟩
        · intro b h w
          have a := (pow b h w).2
          exact ⟨a.1,(combine _ _ _ _ (bound (d.terminal b h))).mp ⟨a.2.1,a.2.2.1⟩⟩
        · intro b h w
          have a := pow b h w
          exact ⟨a.2.2.2.2.2,a.2.2.2.2.1,
            fun h0 => (off b h w (le_antisymm (le_of_not_gt h0) (overlap hd b h w))).1⟩
        · intro b h
          have a := (leg b h).2.2.2.2.2.2.2.2.2
          exact ⟨a.1,a.2.1⟩
        · exact fun t w => ⟨(term t w).1,(term t w).2.1⟩
        · intro t q
          refine ⟨?_,(station t).2.1 q⟩
          rintro w rfl
          exact (term t w).2.2
        · intro b e he
          obtain ⟨f,hf⟩ := tracePlan (cap b) (x.arrival b) (x.departure b) (loss b)
            (fun h w => d.overlap b h w * x.power b h w)
            (fun h w => mul_nonneg (overlap hd b h w) (pow b h w).2.1)
            (arr b) (fun h => (leg b h).2.2.2.2.2.2.2.2.1)
            (fun h => (leg b h).2.2.2.2.2.2.2.1) e he
          refine ⟨f, ?_⟩
          intro i
          have z := hf i
          exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,fun w _ => z.2.2.2.2 w⟩
      · rintro ⟨bat,station,arr,dep,box,pow,used,ev,term,peak,_⟩
        have bound (t) := powerBound (p := p) d.powerRating (rating hd) (x.install t) (station t).1
        refine ⟨bat, fun t => ⟨(station t).1, fun q => (peak t q).2, (station t).2⟩,
          ?_,fun t w => ⟨(term t w).1,(term t w).2,(peak t (d.peak w)).1 w rfl⟩⟩
        intro b h
        have a := (initialOrPrev (cap b) (x.departure b) h (loss b h) (x.arrival b h)).mp (arr b h)
        have z := box b h
        have lo := nonnegCap hd x (d.route b)
        refine ⟨a.1,a.2,le_trans lo z.1.1,le_trans lo z.2.1,z.1.1,z.1.2,z.2.1,z.2.2,
          dep b h,(ev b h).1,(ev b h).2,?_⟩
        intro w
        have u := used b h w
        have a := (combine _ _ _ (x.used b h w) (bound (d.terminal b h))).mpr (pow b h w).2
        exact ⟨fun hw => (bitOff _).mp (off b h w hw).1,(pow b h w).1,a.1,a.2,u.2.1,u.1⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨x,(H d x hd (L d x h)).mp h,rfl,(V d x hd).symm⟩
    · exact fun d hd x h => ⟨x,(H d x hd (R d x h)).mpr h,rfl,V d x hd⟩
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
  | ortopia_try 120000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    · intro d hd y v
      solve
      | rfl
      | ortopia_try 80000 => (simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, exists_prop, exists_and_left])
      | simp only [gold, submitted, WholeReference.model] at hd
        simp [PlanGraph.Reachable, gold, submitted, WholeReference.model, hd]
  | ortopia_try 660000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
  | ortopia_try 180000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd plan value
    simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right]
    all_goals
      first
      | rfl
      | (constructor <;> intro h <;> ortopia_from h)
      | (simp only [Classical.skolem, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] <;>
          first | rfl | (constructor <;> intro h <;> ortopia_from h))
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (gold p).Raw d)
      (hi : (gold p).accepts d) (hx : (gold p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (submitted p) d ((gold p).observe d x) ((gold p).value d x)) =>
      PlanGraph.refOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
      (hi : (gold p).accepts d) (hx : (submitted p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (gold p) d ((submitted p).observe d x) ((submitted p).value d x)) =>
      PlanGraph.candOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | exact .unknown
end
#print axioms finding
#reduce finding.status

theorem wholeVerified : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := finding.proved rfl
#print axioms wholeVerified

#check wholeVerified

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := wholeVerified
#print axioms R13exact
#check R13exact
#check finding
#check wholeVerified
