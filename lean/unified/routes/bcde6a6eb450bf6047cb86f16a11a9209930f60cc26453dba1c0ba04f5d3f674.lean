import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.EReal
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
-- import Mathlib.Data.Real.EReal
namespace Visibility
open MeasureTheory Set Filter WholeReference
open scoped ENNReal BigOperators Topology
variable {p : GParam} {d : GInput p}

def box (d : GInput p) (s : ℝ) := {w : Path | (w 0).1 ≤ s ∧ (w 0).2 ≤ d.upper}
def pair (d : GInput p) (s u : ℝ) :=
  {w : Path | ((w 0).1 ≤ s ∧ (w 0).2 ≤ d.upper) ∧ ((w 1).1 ≤ u ∧ (w 1).2 ≤ d.upper)}

theorem one (h : legal d) (s : ℝ) : d.law (box d s) = ENNReal.ofReal (waitCDF d.rate s) := by
  have hi := h.2.2.2.2.1.2.1 {0} (fun _ => s) (fun _ => d.upper)
  simpa [box,(h.2.2.2.2.2.1 d.upper).2.2.2 le_rfl] using hi

theorem two (h : legal d) (s u : ℝ) :
    d.law (pair d s u) = ENNReal.ofReal (waitCDF d.rate s)*ENNReal.ofReal (waitCDF d.rate u) := by
  have hi := h.2.2.2.2.1.2.1 {0,1} (fun k => if k=0 then s else u) (fun _ => d.upper)
  simpa [pair,(h.2.2.2.2.2.1 d.upper).2.2.2 le_rfl] using hi

theorem witnesses {P : Path → Prop} (hp : ∀ᵐ w ∂d.law, P w)
    (A B : Set Path) (lt : d.law A < d.law B) : ∃ w ∈ B, w ∉ A ∧ P w := by
  by_contra h
  apply (not_le_of_gt lt)
  apply measure_mono_ae
  filter_upwards [hp] with w hw
  exact fun wb => Classical.by_contradiction (fun wa => h ⟨w,wb,wa,hw⟩)

theorem strict (h : legal d) (t : ℝ) (ht : 0<t) :
    d.law (box d t) < d.law (box d (2*t)) ∧
    d.law (pair d t t) < d.law (pair d t (2*t)) := by
  have hr := h.2.2.1
  have e : 0 < waitCDF d.rate t := by
    unfold waitCDF
    rw [if_neg ht.not_lt,sub_pos,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr) ht
  have lt : waitCDF d.rate t < waitCDF d.rate (2*t) := by
    unfold waitCDF
    rw [if_neg ht.not_lt,if_neg (show ¬ 2*t<0 by linarith),sub_lt_sub_iff_left,Real.exp_lt_exp]
    nlinarith [mul_pos hr ht]
  rw [one h,one h,two h,two h,← ENNReal.ofReal_mul e.le,← ENNReal.ofReal_mul e.le]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (e.trans lt)).mpr lt,
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos e (e.trans lt))).mpr (mul_lt_mul_of_pos_left lt e)⟩

/-- Announce U+1 until the first arrival. Immediately after this first
    rejection, the displayed price drops to zero. No private mark enters
    either decision and the current customer's quote uses the left limit. -/
def shown (d : GInput p) (w : Path) (t : ℝ) := if t < (w 0).1 then d.upper+1 else 0
def quote (d : GInput p) (w : Path) (t : ℝ) := if t ≤ (w 0).1 then d.upper+1 else 0
theorem visible (w z : Path) (t : ℝ)
    (a : (w 0).1 ≤ t ↔ (z 0).1 ≤ t) (b : (w 0).1 < t ↔ (z 0).1 < t) :
    shown d w t = shown d z t ∧ quote d w t = quote d z t := by
  constructor
  · simp only [shown,← not_le,a]
  · simp only [quote,← not_lt,b]

theorem adapted (t : ℝ) :
    Measurable (fun w => shown d w t) ∧ Measurable (fun w => quote d w t) := by
  have e : Measurable (fun w : Path => (w 0).1) := (measurable_pi_apply 0).fst
  exact ⟨Measurable.ite (measurableSet_lt measurable_const e) measurable_const measurable_const,
    Measurable.ite (measurableSet_le measurable_const e) measurable_const measurable_const⟩

theorem cadlag (w : Path) (t : ℝ) :
    ContinuousWithinAt (shown d w) (Ici t) t ∧ Tendsto (shown d w) (𝓝[<] t) (𝓝 (quote d w t)) := by
  constructor
  · apply tendsto_const_nhds.congr'
    by_cases h : t < (w 0).1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu
      simp only [shown,if_pos h,if_pos (show u < (w 0).1 from hu)]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [shown,if_neg h,if_neg (not_lt.mpr (le_trans (not_lt.mp h) hu))]
  · apply tendsto_const_nhds.congr'
    by_cases h : t ≤ (w 0).1
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [quote,shown,if_pos h,if_pos (lt_of_lt_of_le (show u<t from hu) h)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (not_le.mp h))] with u hu
      simp only [quote,shown,if_neg h,if_neg (show ¬ u < (w 0).1 from (show (w 0).1<u from hu).not_lt)]

def history (d : GInput p) (w : Path) (t : ℝ) (n : Nat) : List Sale :=
  (List.range n).foldl (fun past k =>
    let a := arrival w k
    if a ≤ t ∧ (past.length+1 : Nat) ≤ d.capacity ∧ quote d w a ≤ (w k).2
    then past++[(a,quote d w a)] else past) []

theorem rejected (w : Path) (t : ℝ) (n : Nat) (mark : (w 0).2 ≤ d.upper)
    (gaps : ∀ k, 0 < (w k).1) (late : t < (w 0).1 ∨ t < (w 1).1) :
    history d w t n = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold history at *
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons]
    dsimp only
    cases n with
    | zero =>
      have first : arrival w 0 = (w 0).1 := by simp [arrival]
      rw [if_neg]
      · rfl
      · intro h
        have hq := h.2.2
        rw [quote,first,if_pos le_rfl] at hq
        linarith
    | succ n =>
      have skip : t < arrival w (n+1) := by
        rcases late with g|g
        · exact g.trans_le (Finset.single_le_sum (f:=fun k => (w k).1)
            (fun k _ => (gaps k).le) (Finset.mem_range.mpr (by omega)))
        · exact g.trans_le (Finset.single_le_sum (f:=fun k => (w k).1)
            (fun k _ => (gaps k).le) (Finset.mem_range.mpr (by omega)))
      simp [skip.not_le]

/-- A common sales-only feedback cannot reproduce the raw policy, even
    after discarding any null set. This separates information structures,
    not optimal values, for every input with the released Poisson law. -/
theorem gap (h : legal d) (t : ℝ) (ht : 0<t) :
    ¬ ∃ x : Policy, ∀ᵐ w ∂d.law, x t (history d w t (visits d w)) = shown d w t := by
  rintro ⟨x,hx⟩
  have joint := hx.and h.2.2.2.2.1.2.2
  obtain ⟨w,ws,wn,hw,g,_⟩ := witnesses joint _ _ (strict h t ht).1
  obtain ⟨z,zs,zn,hz,k,_⟩ := witnesses joint _ _ (strict h t ht).2
  have slow : t < (w 0).1 := lt_of_not_ge (fun v => wn ⟨v,ws.2⟩)
  have next : t < (z 1).1 := lt_of_not_ge (fun v => zn ⟨zs.1,v,zs.2.2⟩)
  rw [rejected w t _ ws.2 g (Or.inl slow),shown,if_pos slow] at hw
  rw [rejected z t _ zs.1.2 k (Or.inr next),shown,if_neg (not_lt.mpr zs.1.1)] at hz
  linarith [h.2.2.2.1]
end Visibility
open Visibility WholeReference MeasureTheory
theorem informationGap {p : GParam} {d : GInput p} (h : (gold p).accepts d) :
    ∃ t ∈ Set.Ioo 0 d.horizon, ¬ ∃ x : Policy,
      ∀ᵐ w ∂d.law, x t (history d w t (visits d w)) = shown d w t := by
  have hp : 0 < d.horizon := (show legal d from h).1
  exact ⟨d.horizon/2,⟨by linarith,by linarith⟩,gap h _ (by linarith)⟩

namespace Demand
open WholeReference MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
variable {p : GParam}
/- The literal H in the LaTeX is "the demand observed up to t and prices
   already used". In particular it does not mandate that a rejection be
   observed. Keep one common observation protocol on both sides. It may
   depend on the realized sales path and the pricing rule. -/
structure Quotes where
  display : Path → ℝ → ℝ
  before : Path → ℝ → ℝ
abbrev State := ℕ × ℝ
abbrev Ledger := Path → ℕ → State
abbrev History := Quotes → Ledger → ℝ → MeasurableSpace Path

def sigma {m : MeasurableSpace Path} (_ : @MeasureTheory.Measure Path m) := m
def regular (d : GInput p) (H : History) (x : Quotes) (z : Ledger) : Prop :=
  @Measurable (Path × ℝ) ℝ (MeasurableSpace.prod (sigma d.law) (inferInstance : MeasurableSpace ℝ)) _ (fun u => x.display u.1 u.2) ∧
  (∀ t ∈ Icc 0 d.horizon, @Measurable Path ℝ (H x z t) _ (fun w => x.display w t)) ∧
  ∀ᵐ w ∂d.law, x.before w 0 = x.display w 0 ∧
    (∀ t ∈ Ico 0 d.horizon, ContinuousWithinAt (x.display w) (Ici t) t) ∧
    ∀ t ∈ Ioc 0 d.horizon, Tendsto (x.display w) (𝓝[<] t) (𝓝 (x.before w t))

def price (x : Quotes) (w : Path) (k : ℕ) := x.before w (arrival w k)
def eligible (d : GInput p) (x : Quotes) (w : Path) (k : ℕ) (s : State) :=
  k < visits d w ∧ (s.1 + 1 : ℕ) ≤ d.capacity ∧ price x w k ≤ (w k).2
def process (d : GInput p) (x : Quotes) (w : Path) : ℕ → State
  | 0 => (0,0)
  | k+1 =>
    let s := process d x w k
    if eligible d x w k s then (s.1+1,s.2+price x w k) else s

/-- The integral at the kth atom uses the previous inventory and left quote.
    No charge is ever based on a newly adjusted price. -/
def delta (d : GInput p) (x : Quotes) (z : Ledger) (w : Path) (k : ℕ) : ℕ :=
  if eligible d x w k (z w k) then 1 else 0
def counts (d : GInput p) (x : Quotes) (z : Ledger) (w : Path) (n : ℕ) :=
   ∑ k ∈ Finset.range n, delta d x z w k
def cash (d : GInput p) (x : Quotes) (z : Ledger) (w : Path) (n : ℕ) :=
   ∑ k ∈ Finset.range n, price x w k * (delta d x z w k : ℝ)
def balance (d : GInput p) (x : Quotes) (z : Ledger) :=
  ∀ w n, z w n = (counts d x z w n,cash d x z w n)
theorem replay (d : GInput p) (x : Quotes) : balance d x (process d x) := by
  intro w n
  induction n with
  | zero => simp [process,counts,cash]
  | succ k ih =>
    rw [process,counts,cash,Finset.sum_range_succ,Finset.sum_range_succ]
    unfold counts cash at ih
    have h := congrArg Prod.fst ih
    have g := congrArg Prod.snd ih
    dsimp only at h g ⊢
    rw [← h,← g]
    by_cases y : eligible d x w k (process d x w k) <;> simp [delta,y]

theorem deterministic {d : GInput p} {x : Quotes} {z : Ledger} (hz : balance d x z) :
    z = process d x := by
  funext w n
  induction n with
  | zero => simpa [counts,cash,process] using hz w 0
  | succ k ih =>
    rw [process, hz w (k+1),counts,cash,Finset.sum_range_succ,Finset.sum_range_succ]
    have h := congrArg Prod.fst (hz w k)
    have g := congrArg Prod.snd (hz w k)
    dsimp only [counts,cash] at h g ⊢
    rw [← h,← g,← ih]
    by_cases y : eligible d x w k (z w k) <;> simp [delta,y]
theorem capacity {d : GInput p} (hd : legal d) (x : Quotes) (w : Path) (n : ℕ) :
    ((process d x w n).1 : ℝ) ≤ d.capacity := by
  induction n with
  | zero => simpa [process] using hd.2.1
  | succ k ih =>
    rw [process]
    dsimp only
    split
    · rename_i h
      exact h.2.1
    · exact ih
theorem noMore (d : GInput p) (x : Quotes) (w : Path) (k : ℕ)
    (h : d.capacity < ((process d x w k).1 + 1 : Nat)) (n : Nat) :
    process d x w (k+n) = process d x w k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,process]
    dsimp only
    rw [ih,if_neg (fun q => (not_le.mpr h) q.2.1)]

def cut (d : GInput p) (w : Path) (t : ℝ) :=
  ((Finset.range (visits d w)).filter fun k => arrival w k ≤ t).card

theorem strictArrival (w : Path) (h : ∀ k, 0 < (w k).1) : StrictMono (arrival w) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold arrival
  rw [Finset.sum_range_succ _ (k+1)]
  exact lt_add_of_pos_right _ (h _)
theorem prefixDate (d : GInput p) (w : Path) (h : ∀ k, 0 < (w k).1) (t : ℝ) :
    Finset.range (cut d w t) = (Finset.range (visits d w)).filter fun k => arrival w k ≤ t := by
  let A := (Finset.range (visits d w)).filter fun k => arrival w k ≤ t
  have size : cut d w t = A.card := rfl
  rw [size]
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_range])
  intro i hi
  by_contra nn
  have fail : i ∉ A := nn
  have sub : A ⊆ Finset.range i := by
    intro j hj
    rw [Finset.mem_range]
    by_contra! le
    obtain ⟨r,g⟩ := Finset.mem_filter.mp hj
    exact fail (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (le.trans_lt (Finset.mem_range.mp r)),
      ((strictArrival w h).monotone le).trans g⟩)
  have u := Finset.card_le_card sub
  rw [Finset.card_range] at u
  exact (not_lt.mpr u) (Finset.mem_range.mp hi)
theorem allDates {d : GInput p} (hd : legal d) :
    ∀ᵐ w ∂d.law, ∀ t, Finset.range (cut d w t) =
       (Finset.range (visits d w)).filter fun k => arrival w k ≤ t := by
  filter_upwards [hd.2.2.2.2.1.2.2] with w hw
  exact prefixDate d w hw.1
def net (d : GInput p) (z : Ledger) (w : Path) :=
  (z w (visits d w)).2 -
    ∑ i, (d.salesPenalty i * max (target (d.salesTarget i) - (z w (cut d w (d.deadline i))).1) 0 +
          d.cashPenalty i * max (target (d.cashTarget i) - (z w (cut d w (d.deadline i))).2) 0)
def rawNet (d : GInput p) (x : Quotes) (z : Ledger) (w : Path) :=
  cash d x z w (visits d w) -
    ∑ i, (d.salesPenalty i * max (target (d.salesTarget i) - counts d x z w (cut d w (d.deadline i))) 0 +
          d.cashPenalty i * max (target (d.cashTarget i) - cash d x z w (cut d w (d.deadline i))) 0)
theorem sameNet {d : GInput p} {x : Quotes} {z : Ledger} (h : balance d x z) :
    net d z = rawNet d x z := by
  funext w
  have e : ∀ n, z w n = (counts d x z w n,cash d x z w n) := h w
  simp only [net,rawNet,e]
def expectation (d : GInput p) (f : Path → ℝ) : EReal :=
   ((∫⁻ w, ENNReal.ofReal (f w) ∂d.law) : EReal) -
   ((∫⁻ w, ENNReal.ofReal (-f w) ∂d.law) : EReal)
def paper (p : GParam) (H : History) : ModelJudge.Model (GInput p) Quotes EReal where
  Raw := fun _ => Quotes
  accepts := legal
  feasible := fun d x => regular d H x (process d x)
  observe := fun _ x => x
  value := fun d x => expectation d (net d (process d x))
  sense := .max
def original (p : GParam) (H : History) : ModelJudge.Model (GInput p) Quotes EReal where
  Raw := fun _ => Quotes × Ledger
  accepts := legal
  feasible := fun d x => regular d H x.1 x.2 ∧ balance d x.1 x.2 ∧ ∀ w n, ((x.2 w n).1 : ℝ) ≤ d.capacity
  observe := fun _ x => x.1
  value := fun d x => expectation d (rawNet d x.1 x.2)
  sense := .max
end Demand
open Demand
theorem effective (p : GParam) (H : History) :
    PlanGraph.Equivalent (paper p H) (original p H) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    refine ⟨(x,process d x),⟨hx,replay d x,capacity hd x⟩,rfl,?_⟩
    exact congrArg (expectation d) (sameNet (replay d x)).symm
  · intro d hd y hy
    obtain ⟨x,z⟩ := y
    have e : z = process d x := deterministic hy.2.1
    subst z
    exact ⟨x,hy.1,rfl,congrArg (expectation d) (sameNet (replay d x))⟩
end
#print axioms informationGap
#print axioms Demand.replay
#print axioms Demand.deterministic
#print axioms Demand.capacity
#print axioms Demand.noMore
#print axioms Demand.allDates
#print axioms Demand.sameNet
#print axioms Visibility.adapted
#print axioms Visibility.visible
#print axioms Visibility.cadlag
#print axioms Visibility.rejected
#print axioms effective

#check informationGap
#check Demand.replay
#check Demand.deterministic
#check Demand.capacity
#check Demand.noMore
#check Demand.allDates
#check Demand.sameNet
#check Visibility.adapted
#check Visibility.visible
#check Visibility.cadlag
#check Visibility.rejected
#check effective
