import Submission
import PlanGraph
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory intervalIntegral
open scoped BigOperators

namespace SurvivalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

-- Both bounds use the same mesh. The error telescopes across cells
-- even at atoms of the distribution.
def lower (f : ℝ → ℝ) (w : ℝ) (n : ℕ) :=
  w * ∑ i ∈ Finset.range n, f (((i : ℝ)+1)*w)

theorem sandwich (f : ℝ → ℝ) (mono : Antitone f) (w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    lower f w n ≤ (∫ x in (0:ℝ)..(n:ℝ)*w, f x) ∧
    (∫ x in (0:ℝ)..(n:ℝ)*w, f x) ≤ lower f w n + w*(f 0-f ((n:ℝ)*w)) := by
  induction n with
  | zero => simp [lower]
  | succ n ih =>
    let a := (n:ℝ)*w
    let b := ((n:ℝ)+1)*w
    have width : b - a = w := by dsimp [a,b]; ring
    have ab : a ≤ b := sub_nonneg.mp (width.symm ▸ hw)
    have low := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => f b) (g := f) ab intervalIntegrable_const
      mono.intervalIntegrable (fun _ h => mono h.2)
    have high := intervalIntegral.integral_mono_on (μ := volume)
      (f := f) (g := fun _ => f a) ab mono.intervalIntegrable
      intervalIntegrable_const (fun _ h => mono h.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,width] at low high
    have split : (∫ x in (0:ℝ)..b, f x) = (∫ x in (0:ℝ)..a, f x) +
        (∫ x in a..b, f x) :=
      (integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable).symm
    have step : lower f w (n+1) = lower f w n + w * f b := by
      unfold lower
      rw [Finset.sum_range_succ,mul_add]
    rw [Nat.cast_succ,split,step]
    constructor
    · exact add_le_add ih.1 low
    · calc
        _ ≤ lower f w n + w * (f 0 - f a) + w * f a := add_le_add ih.2 high
        _ = _ := by ring

theorem dyadic (f : ℝ → ℝ) (mono : Antitone f) (bounds : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) :
    sSup (Set.range fun n : ℕ => lower f (q/((2^n : ℕ) : ℝ)) (2^n)) =
      ∫ x in Set.Icc (0:ℝ) q, f x := by
  rw [integral_Icc_eq_integral_Ioc,← integral_of_le hq]
  let g := fun n : ℕ => lower f (q/((2^n : ℕ) : ℝ)) (2^n)
  have approx (n : ℕ) : g n ≤ (∫ x in (0:ℝ)..q, f x) ∧
      (∫ x in (0:ℝ)..q, f x) ≤ g n + q/(2:ℝ)^n := by
    have pos : 0 < ((2^n : ℕ) : ℝ) := by positivity
    have nonneg := div_nonneg hq pos.le
    have pair := sandwich f mono _ nonneg (2^n)
    rw [mul_div_cancel₀ q pos.ne'] at pair
    refine ⟨pair.1, le_trans pair.2 (add_le_add le_rfl ?_)⟩
    have small := mul_le_of_le_one_right nonneg (show f 0 - f q ≤ 1 from
      le_trans (sub_le_self _ (bounds q).1) (bounds 0).2)
    simpa using small
  have upper : (∫ x in (0:ℝ)..q, f x) ∈ upperBounds (Set.range g) := by
    rintro _ ⟨n,rfl⟩
    exact (approx n).1
  apply le_antisymm (csSup_le (Set.range_nonempty g) upper)
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (q/e) (show (1:ℝ)<2 by norm_num)
  have he' := (div_lt_iff he).mp hn
  rw [mul_comm] at he'
  exact (approx n).2.trans (add_le_add
    (le_csSup (show BddAbove (Set.range g) from ⟨_,upper⟩) (Set.mem_range_self n))
    ((div_lt_iff (by positivity)).mpr he').le)

open WholeReference
def expected (d : Market) (s : Bool) (q : ℝ) :=
  ∫ x in Set.Icc (0:ℝ) q, (1 - d.cdf s x)
theorem salesEq (d : Market) (s : Bool) (hd : distribution (d.cdf s)) (q : ℝ) (hq : 0 ≤ q) :
    units (d.cdf s) q = expected d s q :=
  dyadic (fun x => 1 - d.cdf s x) (fun _ _ h => sub_le_sub_left (hd.2.1 h) _)
    (fun z => ⟨sub_nonneg.mpr (hd.1 z).2.1,sub_le_self _ (hd.1 z).1⟩) q hq

def payoff (d : Market) (s : Bool) (x : Contract) :=
  (d.retail + x.rebate) * expected d s x.amount - x.transfer

def avg (d : Market) (x : Contract) :=
  mixture d (payoff d true x) (payoff d false x)
def one (d : Market) (x : Contract) :=
  domain x ∧ 0 ≤ avg d x ∧
    mixture d (max (payoff d true x) 0) (max (payoff d false x) 0) -
      d.forecastingCost ≤ avg d x

def two (d : Market) (x y : Contract) :=
  let a := payoff d true x
  let b := payoff d false y
  let v := mixture d a b - d.forecastingCost
  domain x ∧ domain y ∧ payoff d true y ≤ a ∧ 0 ≤ a ∧
    payoff d false x ≤ b ∧ 0 ≤ b ∧ avg d x ≤ v ∧ avg d y ≤ v ∧ 0 ≤ v

def gain (d : Market) (x : Contract) (u : ℝ) :=
  x.transfer - d.cost * x.amount - x.rebate * u

-- This independent comparison bit reports a property of the two families.
-- It does not require either family's supremum to be attained.
def comparison (d : Market) :=
  ∃ x y, two d x y ∧ ∃ r : ℝ,
    mixture d (gain d x (expected d true x.amount)) (gain d y (expected d false y.amount)) > r ∧
      ∀ z, one d z →
        gain d z (mixture d (expected d true z.amount) (expected d false z.amount)) ≤ r

def options (d : Market) : (p : Bool) → Plan p → Prop
  | false, x => one d x
  | true, (x,y) => two d x y

theorem actual (p : Bool) (d : Market) (x : Plan p) (b : Bool) :
    (submitted p).feasible d (x,b) ↔
      options d p x ∧ (b = true ↔ comparison d) := by
  cases p with
  | false => rfl
  | true => rcases x with ⟨x,y⟩; rfl

theorem sides (d : Market) (hd : ∀ s, distribution (d.cdf s))
    (x : Contract) (hx : domain x) (s : Bool) :
    retailer d (some s) x = payoff d s x := by
  simp only [retailer,sales,payoff,salesEq d s (hd s) _ hx.1]

theorem prior (d : Market) (hd : ∀ s, distribution (d.cdf s))
    (x : Contract) (hx : domain x) :
    retailer d none x = avg d x := by
  simp only [retailer,sales,avg,payoff,mixture,salesEq d true (hd true) _ hx.1,
    salesEq d false (hd false) _ hx.1]
  ring

theorem contracts (d : Market) (hd : ∀ s, distribution (d.cdf s))
    (p : Bool) (x : Plan p) : feasible d p x ↔ options d p x := by
  cases p with
  | false =>
    change (domain x ∧ _) ↔ one d x
    unfold one
    apply and_congr_right
    intro hx
    rw [prior d hd x hx, sides d hd x hx, sides d hd x hx]
  | true =>
    rcases x with ⟨h,l⟩
    simp only [feasible,options,two]
    apply and_congr_right
    intro hh
    apply and_congr_right
    intro hl
    simp only [sides d hd h hh, sides d hd l hl, prior d hd h hh, prior d hd l hl]
    exact and_congr_right (fun _ => and_left_comm)

theorem earns (d : Market) (hd : ∀ s, distribution (d.cdf s))
    (p : Bool) (x : Plan p) (b : Bool) (hx : feasible d p x) :
    (model p).value d x = (submitted p).value d (x,b) := by
  cases p with
  | false =>
    change producer d none x = gain d x
      (mixture d (expected d true x.amount) (expected d false x.amount))
    simp only [producer,sales,gain,salesEq d true (hd true) _ hx.1.1,
      salesEq d false (hd false) _ hx.1.1]
  | true =>
    rcases x with ⟨h,l⟩
    change mixture d (producer d (some true) h) (producer d (some false) l) =
      mixture d (gain d h (expected d true h.amount)) (gain d l (expected d false l.amount))
    simp only [producer,sales,gain,salesEq d true (hd true) _ hx.1.1,
      salesEq d false (hd false) _ hx.2.1.1]

theorem both (p : GParam) : PlanGraph.Equivalent (model p) (submitted p) := by
  classical
  refine PlanGraph.equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d hd x hx
    let b := decide (comparison d)
    exact ⟨(x,b), (actual p d x b).mpr ⟨(contracts d hd.2.2.1 p x).mp hx,
      by simp [b]⟩, rfl, (earns d hd.2.2.1 p x b hx).symm⟩
  · intro d hd y hy
    rcases y with ⟨x,b⟩
    have hx := (contracts d hd.2.2.1 p x).mpr ((actual p d x b).mp hy).1
    exact ⟨x,hx,rfl,earns d hd.2.2.1 p x b hx⟩

end
end SurvivalIntegral
#print axioms SurvivalIntegral.sandwich
#print axioms SurvivalIntegral.dyadic
#print axioms SurvivalIntegral.salesEq
#print axioms SurvivalIntegral.actual
#print axioms SurvivalIntegral.contracts
#print axioms SurvivalIntegral.earns
#print axioms SurvivalIntegral.both
