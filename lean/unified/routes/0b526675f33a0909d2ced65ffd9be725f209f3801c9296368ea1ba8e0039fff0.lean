import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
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
-- import Mathlib.Analysis.SpecialFunctions.Integrals
-- import Mathlib.Analysis.Calculus.LocalExtr.Basic
-- import Mathlib.Tactic.FieldSimp
open TradeCreditEconomicResponse MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Credit
set_option maxHeartbeats 300000
open Lean in
macro "refsurvival" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "survival"
open Lean in
macro "refintegrated" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "integrated"
open Lean in
macro "refbank" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "bank"
open Lean in
macro "reffinance" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "finance"
open Lean in
macro "refretailer" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "retailer"
open Lean in
macro "refsupplier" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "supplier"
open Lean in
macro "refregular" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "regular"
open Lean in
macro "refuniform" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "TradeCreditEconomicResponse") "uniform"

variable {d : Input} {U : ℝ} {w : Prices}
structure Law (d : Input) (U : ℝ) : Prop where
  cash : 0 < d.cash
  cost : 0 < d.cost
  top : d.cost ≤ 1
  loss : d.bankLoss ∈ Icc (0:ℝ) 1
  creditRate : d.creditLoss ∈ Icc (0:ℝ) 1
  prob : IsProbabilityMeasure d.demand
  pos : 0 < U
  cdf : ∀ x, (d.demand (Iic x)).toReal = max 0 (min 1 (x/U))
def offer (d : Input) (w : Prices) := d.cost ≤ w.cash ∧ w.cash ≤ w.credit ∧ w.credit ≤ 1
def S (U x : ℝ) : ℝ := 1 - min x U / U
def J (U x : ℝ) : ℝ := ∫ s in (0:ℝ)..x, S U s
def A (d : Input) := 1+d.bankLoss
def poly (d : Input) (U b : ℝ) := b - A d*b^2/(2*U)
def R (d : Input) (U b : ℝ) := poly d U (min b U)
def m (d : Input) (U b : ℝ) := 1 - A d*b/U
theorem lawExists {p : GParam} (hd : (gold p).accepts d) : ∃ U, Law d U := by
  change refregular d ∧ refuniform d at hd
  obtain ⟨h,c,y,U,hu,he⟩ := hd
  exact ⟨U,h.1,c,y,h.2.1,h.2.2.1,h.2.2.2.1,hu,he⟩
theorem Law.cdfPos (h : Law d U) {x : ℝ} (hx : 0 ≤ x) :
    (d.demand (Iic x)).toReal = min x U / U := by
  rw [h.cdf,max_eq_right (le_min zero_le_one (div_nonneg hx h.pos.le))]
  rcases le_total x U with le|le
  · rw [min_eq_left le,min_eq_right ((div_le_one h.pos).mpr le)]
  · rw [min_eq_right le,div_self h.pos.ne',min_eq_left ((one_le_div h.pos).mpr le)]
theorem Law.dist (h : Law d U) :
    d.demand = ENNReal.ofReal (U⁻¹) • (volume.restrict (Ioc 0 U)) := by
  letI := h.prob
  apply Measure.ext_of_Iic
  intro x
  have he : Iic x ∩ Ioc 0 U = Ioc 0 (min x U) := by
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    tauto
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Ioc,
    sub_zero,smul_eq_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr h.pos.le)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top d.demand (Iic x))]
  rcases le_total 0 x with h0|h0
  · rw [h.cdfPos h0,div_eq_mul_inv,mul_comm]
  · have h1 : min x U = x := min_eq_left (h0.trans h.pos.le)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h.pos.le) h0
    rw [h1,h.cdf,max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg h0 h.pos.le)),
      ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h2]
theorem Law.surv (h : Law d U) {x : ℝ} (hx : 0 ≤ x) : refsurvival d x = S U x := by
  letI := h.prob
  change (d.demand (Ioi x)).toReal = _
  rw [← compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,h.cdfPos hx]
  simp [S]
theorem Law.bank (h : Law d U) {x : ℝ} (hx : 0 ≤ x) : refbank d x = R d U x := by
  have he : (∫ s in Ioc 0 x, s ∂d.demand) = U⁻¹*((min x U)^2/2) := by
    rw [h.dist,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,
      sup_idem,inf_eq_min,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr h.pos.le),
      smul_eq_mul,← intervalIntegral.integral_of_le (le_min hx h.pos.le),integral_id]
    ring
  change (1-d.bankLoss)*(∫ s in Ioc 0 x, s ∂d.demand) + x*refsurvival d x = _
  rw [he,h.surv hx]
  unfold S R poly A
  rcases le_total x U with le|le
  · rw [min_eq_left le];ring
  · rw [min_eq_right le,div_self h.pos.ne']
    field_simp [h.pos.ne'];ring
theorem Law.credit (h : Law d U) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) (hu : t ≤ U) :
    (∫ s in Ioc b t, s-b ∂d.demand) = (t-b)^2/(2*U) := by
  rw [h.dist,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,
    sup_eq_left.mpr hb,inf_eq_left.mpr hu,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr h.pos.le),
    smul_eq_mul,← intervalIntegral.integral_of_le ht,intervalIntegral.integral_sub (f:=fun x : ℝ => x) (g:=fun _ => b)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring
theorem conS (U : ℝ) : Continuous (S U) :=
  continuous_const.sub ((continuous_id.min continuous_const).div_const _)
theorem derivJ (U x : ℝ) : HasDerivAt (J U) (S U x) x :=
  intervalIntegral.integral_hasDerivAt_right ((conS U).intervalIntegrable _ _)
    (conS U).stronglyMeasurable.stronglyMeasurableAtFilter (conS U).continuousAt
theorem conJ (U : ℝ) : Continuous (J U) :=
  continuous_iff_continuousAt.mpr (fun x => (derivJ U x).continuousAt)
theorem Jzero (U : ℝ) : J U 0 = 0 := by simp [J]
theorem Jmono (hu : 0 < U) : Monotone (J U) := by
  apply monotone_of_hasDerivAt_nonneg (derivJ U)
  intro x
  exact sub_nonneg.mpr ((div_le_one hu).mpr (min_le_right _ _))
theorem Jsat (hu : 0 < U) {x : ℝ} (hx : U ≤ x) : J U x = J U U := by
  have he : (∫ s in U..x, S U s) = 0 := by
    have hz : EqOn (S U) (fun _ => 0) (uIcc U x) := by
      intro t ht
      rw [uIcc_of_le hx] at ht
      rw [S,min_eq_right ht.1,div_self hu.ne',sub_self]
    rw [intervalIntegral.integral_congr hz]
    simp
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals ((conS U).intervalIntegrable 0 U)
       ((conS U).intervalIntegrable U x),he,add_zero]
theorem Law.intEq (h : Law d U) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    refintegrated d x y = J U y - J U x := by
  have he : (∫ s in x..y, refsurvival d s) = ∫ s in x..y, S U s := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact h.surv ((le_min hx hy).trans ht.1)
  change (∫ s in Ioc x y, refsurvival d s ∂StieltjesFunction.id.measure) -
    (∫ s in Ioc y x, refsurvival d s ∂StieltjesFunction.id.measure) = _
  rw [← Real.volume_eq_stieltjes_id,J,J,
    ← intervalIntegral.integral_add_adjacent_intervals ((conS U).intervalIntegrable 0 x)
       ((conS U).intervalIntegrable x y),add_sub_cancel_left,← he]
  rfl


theorem Ulimit (h : Law d U) : 1 ≤ A d ∧ A d ≤ 2 := by
  unfold A
  constructor <;> linarith only [h.loss.1,h.loss.2]
theorem Apos (h : Law d U) : 0 < A d := zero_lt_one.trans_le (Ulimit h).1
theorem Rpos (h : Law d U) {b : ℝ} (hb : 0 < b) (hu : b < U) : 0 < R d U b := by
  rw [R,min_eq_left hu.le,poly]
  apply sub_pos.mpr
  rw [div_lt_iff (by linarith only [h.pos] : 0 < 2*U)]
  have g := mul_le_mul_of_nonneg_right (Ulimit h).2 (sq_nonneg b)
  nlinarith only [g,mul_pos hb (sub_pos.mpr hu)]
theorem Rnn (h : Law d U) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ R d U b := by
  unfold R poly
  apply sub_nonneg.mpr
  rw [div_le_iff (by linarith only [h.pos] : 0 < 2*U)]
  have g := mul_le_mul_of_nonneg_right (Ulimit h).2 (sq_nonneg (min b U))
  nlinarith only [g,mul_nonneg (le_min hb h.pos.le) (sub_nonneg.mpr (min_le_right b U))]
theorem Rzero (h : Law d U) : R d U 0 = 0 := by simp [R,min_eq_left h.pos.le,poly]
theorem up (h : Law d U) (g : offer d w) : 0 < w.cash := h.cost.trans_le g.1
theorem vp (h : Law d U) (g : offer d w) : 0 < w.credit := (up h g).trans_le g.2.1

def X (d : Input) (U : ℝ) (w : Prices) (b : ℝ) := (d.cash+R d U b)/w.cash
def free (q : ℝ) : Response := ⟨q,q,0,0⟩
def fund (d : Input) (U : ℝ) (w : Prices) (b y : ℝ) : Response :=
  ⟨X d U w b+y,X d U w b,b,b+w.credit*y⟩
def options (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  (∃ q, 0 ≤ q ∧ q ≤ d.cash/w.cash ∧ a = free q) ∨
  ∃ b y, 0 ≤ b ∧ 0 ≤ y ∧ a = fund d U w b y
def alternatives (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  0 ≤ a.cashQuantity ∧ a.cashQuantity ≤ a.quantity ∧ 0 ≤ a.bankThreshold ∧
  a.totalThreshold = a.bankThreshold+w.credit*(a.quantity-a.cashQuantity) ∧
  ((w.cash*a.cashQuantity < d.cash ∧ a.quantity=a.cashQuantity ∧ a.bankThreshold=0) ∨
   (d.cash ≤ w.cash*a.cashQuantity ∧ w.cash*a.cashQuantity-d.cash = R d U a.bankThreshold))
def P (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  if w.cash*a.cashQuantity < d.cash then J U a.quantity - w.cash*a.quantity
  else J U a.quantity - J U a.totalThreshold - d.cash
def best (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  options d U w a ∧ ∀ z, options d U w z → P d U w z ≤ P d U w a
theorem xp (h : Law d U) (g : offer d w) {b : ℝ} (hb : 0 ≤ b) : 0 < X d U w b :=
  div_pos (add_pos_of_pos_of_nonneg h.cash (Rnn h hb)) (up h g)
theorem xEq (h : Law d U) (g : offer d w) (b : ℝ) :
    w.cash*X d U w b = d.cash+R d U b := by rw [X,mul_div_cancel₀ _ (up h g).ne']
theorem full (h : Law d U) (g : offer d w) (a : Response) :
    options d U w a ↔ alternatives d U w a := by
  constructor
  · rintro (⟨q,hq,hq',rfl⟩|⟨b,y,hb,hy,rfl⟩)
    · have l : w.cash*q ≤ d.cash := by rw [mul_comm];exact (le_div_iff (up h g)).mp hq'
      refine ⟨hq,le_rfl,le_rfl,by simp [free],?_⟩
      rcases l.lt_or_eq with l|l
      · exact .inl ⟨l,rfl,rfl⟩
      · right
        exact ⟨l.ge,by simp [free,l,Rzero h]⟩
    · refine ⟨(xp h g hb).le,le_add_of_nonneg_right hy,hb,by simp [fund],.inr ⟨?_,?_⟩⟩
      · simp only [fund,xEq h g]
        exact le_add_of_nonneg_right (Rnn h hb)
      · simp [fund,xEq h g]
  · rcases a with ⟨q,x,b,t⟩
    rintro ⟨hx,hq,hb,ht,hs⟩
    dsimp only at *
    subst t
    rcases hs with ⟨l,e,rfl⟩|⟨_,e⟩
    · subst q
      refine .inl ⟨x,hx,(le_div_iff (up h g)).mpr (by rw [mul_comm]; exact l.le),?_⟩
      simp [free]
    · have xe : X d U w b = x := by
        rw [X,div_eq_iff (up h g).ne']
        linarith
      refine Or.inr ⟨b,q-x,hb,sub_nonneg.mpr hq,?_⟩
      simp [fund,xe]
theorem altFinance (h : Law d U) (g : offer d w) (a : Response) :
    reffinance d w a ↔ options d U w a ∧ (w.cash*a.cashQuantity=d.cash → a.bankThreshold=0) := by
  rw [full h g]
  unfold alternatives
  constructor
  · rintro ⟨hx,hq,hb,ht,hh⟩
    split_ifs at hh with hl
    · exact ⟨⟨hx,hq,hb,ht,.inl ⟨hl,hh⟩⟩,fun _ => hh.2⟩
    · exact ⟨⟨hx,hq,hb,ht,.inr ⟨le_of_not_gt hl,(h.bank hb).symm.trans hh.1 |>.symm⟩⟩,hh.2⟩
  · rintro ⟨⟨hx,hq,hb,ht,hh⟩,hu⟩
    refine ⟨hx,hq,hb,ht,?_⟩
    rcases hh with ⟨lt,he⟩|⟨ge,he⟩
    · rw [if_pos lt]; exact he
    · rw [if_neg ge.not_lt]; exact ⟨(h.bank hb).trans he.symm,hu⟩
theorem retailEq (h : Law d U) (g : offer d w) {a : Response} (ha : options d U w a) :
    refretailer d w a = P d U w a := by
  obtain ⟨hx,hq,hb,ht,_⟩ := (full h g a).mp ha
  have ht' : 0 ≤ a.totalThreshold := ht.symm ▸ add_nonneg hb (mul_nonneg (vp h g).le (sub_nonneg.mpr hq))
  change (if _ then refintegrated d 0 a.quantity - _ else refintegrated d a.totalThreshold a.quantity - _) = _
  rw [h.intEq le_rfl (hx.trans hq),Jzero,sub_zero,h.intEq ht' (hx.trans hq)]
  rfl
def C (U : ℝ) (w : Prices) (q : ℝ) := J U q - w.cash*q
def F (d : Input) (U : ℝ) (w : Prices) (b y : ℝ) :=
  J U (X d U w b+y) - J U (b+w.credit*y) - d.cash
theorem freeValue (h : Law d U) (g : offer d w) {q : ℝ} (hq : q ≤ d.cash/w.cash) :
    P d U w (free q) = C U w q := by
  have hh := (le_div_iff (up h g)).mp hq
  rw [mul_comm] at hh
  simp only [P,free,C,Jzero,sub_zero]
  split
  · rfl
  · rw [hh.antisymm (by exact le_of_not_gt (by assumption))]
theorem fundValue (h : Law d U) (g : offer d w) {b : ℝ} (hb : 0 ≤ b) (y : ℝ) :
    P d U w (fund d U w b y) = F d U w b y := by
  simp only [P,fund,xEq h g,if_neg (not_lt.mpr (le_add_of_nonneg_right (Rnn h hb) : d.cash ≤ _))]
  rfl


theorem zeroOK (h : Law d U) (g : offer d w) :
    options d U w (free 0) ∧ P d U w (free 0) = 0 := by
  have he := (div_pos h.cash (up h g)).le
  exact ⟨Or.inl ⟨0,le_rfl,he,rfl⟩,by rw [freeValue h g he,C,Jzero]; ring⟩
theorem gains (h : Law d U) {q t : ℝ} (hz : 0 ≤ J U q - J U t - d.cash) :
    t < q ∧ t < U := by
  have hj : J U t < J U q := by linarith only [h.cash,hz]
  refine ⟨lt_of_not_ge (fun hq => hj.not_le (Jmono h.pos hq)),?_⟩
  by_contra! h'
  rw [Jsat h.pos h'] at hj
  rcases le_total q U with le|le
  · exact hj.not_le (Jmono h.pos le)
  · rw [Jsat h.pos le] at hj; exact lt_irrefl _ hj
theorem nonnegativeFinance (h : Law d U) (g : offer d w) {a : Response}
    (ha : options d U w a) (hp : 0 ≤ P d U w a) : reffinance d w a := by
  rw [altFinance h g]
  refine ⟨ha,?_⟩
  intro eq
  obtain ⟨_,hq,hb,ht,hu⟩ := (full h g a).mp ha
  rcases hu with hr|hr
  · exact hr.2.2
  · by_contra hn
    rw [P,if_neg eq.not_lt] at hp
    have le : a.bankThreshold ≤ a.totalThreshold := by
      rw [ht]
      exact le_add_of_nonneg_right (mul_nonneg (vp h g).le (sub_nonneg.mpr hq))
    have he := Rpos h (hb.lt_of_ne (Ne.symm hn)) (le.trans_lt (gains h hp).2)
    linarith only [hr.2,eq,he]
def publicBest (d : Input) (w : Prices) (a : Response) :=
  reffinance d w a ∧ ∀ z, reffinance d w z → refretailer d w z ≤ refretailer d w a
theorem bestEq (h : Law d U) (g : offer d w) (a : Response) :
    best d U w a ↔ publicBest d w a := by
  have h0 := zeroOK h g
  constructor
  · rintro ⟨ha,hmax⟩
    have hp : 0 ≤ P d U w a := h0.2 ▸ hmax _ h0.1
    refine ⟨nonnegativeFinance h g ha hp,?_⟩
    intro z hz
    have hm := ((altFinance h g z).mp hz).1
    rw [retailEq h g hm,retailEq h g ha]
    exact hmax _ hm
  · rintro ⟨ha,hmax⟩
    have ho := ((altFinance h g a).mp ha).1
    have hz := hmax _ (nonnegativeFinance h g h0.1 h0.2.ge)
    rw [retailEq h g h0.1,retailEq h g ho,h0.2] at hz
    refine ⟨ho,?_⟩
    intro z h'
    by_cases hn : 0 ≤ P d U w z
    · rw [← retailEq h g h',← retailEq h g ho]
      exact hmax _ (nonnegativeFinance h g h' hn)
    · exact (le_of_not_ge hn).trans hz
set_option maxHeartbeats 650000 in
theorem bestExists (h : Law d U) (g : offer d w) : ∃ a, best d U w a := by
  have c : Continuous (C U w) := (conJ U).sub (continuous_const.mul continuous_id)
  have f : Continuous (fun z : ℝ × ℝ => F d U w z.1 z.2) := by
    have hc : Continuous (X d U w) := by
      have v : Continuous (fun b : ℝ => min b U) := continuous_id.min continuous_const
      exact (continuous_const.add (v.sub ((continuous_const.mul (v.pow 2)).div_const _))).div_const _
    exact ((conJ U |>.comp ((hc.comp continuous_fst).add continuous_snd)).sub
      (conJ U |>.comp (continuous_fst.add (continuous_const.mul continuous_snd)))).sub continuous_const
  have l := (div_pos h.cash (up h g)).le
  have l' := (div_pos h.pos (vp h g)).le
  obtain ⟨q,hq,hq'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l) c.continuousOn
  obtain ⟨⟨b,y⟩,⟨hb,hy⟩,hf⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (Set.Nonempty.prod (nonempty_Icc.mpr h.pos.le) (nonempty_Icc.mpr l')) f.continuousOn
  have fm : ∀ i j, 0 ≤ i → 0 ≤ j → F d U w i j ≤ max (C U w q) (F d U w b y) := by
    intro i j hi hj
    rcases le_total (F d U w i j) 0 with hn|hn
    · have h0 : C U w 0 ≤ C U w q := isMaxOn_iff.mp hq' 0 ⟨le_rfl,l⟩
      simp only [C,Jzero,mul_zero,sub_zero] at h0
      exact le_max_of_le_left (hn.trans h0)
    · have ht : i+w.credit*j < U := (gains h hn).2
      have hu : i ≤ U := by linarith only [ht,mul_nonneg (vp h g).le hj]
      have hv : j ≤ U/w.credit := (le_div_iff (vp h g)).mpr (by nlinarith only [hi,ht])
      apply le_max_of_le_right
      exact isMaxOn_iff.mp hf (i,j) ⟨⟨hi,hu⟩,⟨hj,hv⟩⟩
  have upper (z : Response) (hz : options d U w z) :
      P d U w z ≤ max (C U w q) (F d U w b y) := by
    rcases hz with ⟨r,hr,hh,rfl⟩|⟨i,j,hi,hj,rfl⟩
    · rw [freeValue h g hh]
      exact le_max_of_le_left (isMaxOn_iff.mp hq' r ⟨hr,hh⟩)
    · rw [fundValue h g hi]
      exact fm i j hi hj
  rcases le_total (C U w q) (F d U w b y) with e|e
  · refine ⟨_,Or.inr ⟨b,y,hb.1,hy.1,rfl⟩,?_⟩
    intro z hz
    rw [fundValue h g hb.1]
    exact (upper z hz).trans_eq (max_eq_right e)
  · refine ⟨_,Or.inl ⟨q,hq.1,hq.2,rfl⟩,?_⟩
    intro z hz
    rw [freeValue h g hq.2]
    exact (upper z hz).trans_eq (max_eq_left e)


theorem rightD {f : ℝ → ℝ} {x y a : ℝ} (hf : HasDerivAt f a x) (lt : x < y)
    (h : ∀ q, x ≤ q → q ≤ y → f q ≤ f x) : a ≤ 0 := by
  apply le_of_tendsto hf.tendsto_slope_zero_right
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < y-x :=
    (eventually_lt_nhds (sub_pos.mpr lt)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu] with t ht he
  have hp : 0 < t := ht
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
    (sub_nonpos.mpr (h _ (le_add_of_nonneg_right hp.le) (by linarith)))
theorem leftD {f : ℝ → ℝ} {x y a : ℝ} (hf : HasDerivAt f a x) (lt : y < x)
    (h : ∀ q, y ≤ q → q ≤ x → f q ≤ f x) : 0 ≤ a := by
  apply ge_of_tendsto hf.tendsto_slope_zero_left
  have hu : ∀ᶠ t in 𝓝[<] (0:ℝ), y-x < t :=
    (eventually_gt_nhds (sub_neg.mpr lt)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu] with t ht he
  have hp : t < 0 := ht
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hp.le)
    (sub_nonpos.mpr (h _ (by linarith) (add_le_of_nonpos_right hp.le)))
theorem boundsD {f : ℝ → ℝ} {x a : ℝ} (hf : HasDerivAt f a x) (hx : 0 ≤ x)
    (h : ∀ q, 0 ≤ q → f q ≤ f x) : a ≤ 0 ∧ (0 < x → a = 0) := by
  have hn := rightD hf (lt_add_one x) (fun q hq _ => h q (hx.trans hq))
  exact ⟨hn,fun p => hn.antisymm (leftD hf p (fun q hq _ => h q hq))⟩
theorem derivC (U : ℝ) (w : Prices) (q : ℝ) :
    HasDerivAt (C U w) (S U q - w.cash) q := by
  simpa only [mul_one,id_eq] using (derivJ U q).sub ((hasDerivAt_id q).const_mul w.cash)
theorem derivX (d : Input) (w : Prices) {b : ℝ} (hb : b < U) :
    HasDerivAt (X d U w) (m d U b/w.cash) b := by
  have hc : HasDerivAt (poly d U) (m d U b) b := by
    have hh := (hasDerivAt_id b).sub ((((hasDerivAt_id b).pow 2).const_mul (A d)).div_const (2*U))
    convert hh using 1
    simp [m]
    ring
  apply ((hc.const_add d.cash).div_const w.cash).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hb] with x hx
  simp only [X,R,min_eq_left hx.le]
theorem derivB (d : Input) (w : Prices) {b : ℝ} (hb : b < U) (y : ℝ) :
    HasDerivAt (fun z => F d U w z y)
      (S U (X d U w b+y)*(m d U b/w.cash) - S U (b+w.credit*y)) b := by
  have c := (derivJ U _).comp b ((derivX d w hb).add_const y)
  have t := (derivJ U _).comp b ((hasDerivAt_id b).add_const (w.credit*y))
  simpa only [mul_one,id_eq,Function.comp_def] using (c.sub t).sub_const d.cash
theorem derivY (d : Input) (U : ℝ) (w : Prices) (b y : ℝ) :
    HasDerivAt (fun z => F d U w b z)
      (S U (X d U w b+y) - w.credit*S U (b+w.credit*y)) y := by
  have c := (derivJ U _).comp y ((hasDerivAt_id y).const_add (X d U w b))
  have t := (derivJ U _).comp y (((hasDerivAt_id y).const_mul w.credit).const_add b)
  simpa only [mul_one,id_eq,Function.comp_def,mul_comm _ w.credit] using (c.sub t).sub_const d.cash


def B (d : Input) (U : ℝ) (w : Prices) := U*(1-w.cash/w.credit)/A d
def Q (d : Input) (U : ℝ) (w : Prices) := U*(1-w.credit) + w.credit*B d U w
def H (d : Input) (U : ℝ) (w : Prices) := w.cash*Q d U w - R d U (B d U w)
def N (U : ℝ) (w : Prices) := U*w.cash*(1-w.cash)
theorem Szero (h : Law d U) : S U 0 = 1 := by simp [S,min_eq_left h.pos.le]
theorem Spos (h : Law d U) (q : ℝ) : 0 < S U q ↔ q < U := by
  rw [S,sub_pos,div_lt_one h.pos,min_lt_iff]
  simp
theorem Snn (h : Law d U) (q : ℝ) : 0 ≤ S U q :=
  sub_nonneg.mpr ((div_le_one h.pos).mpr (min_le_right _ _))
theorem Slinear (h : Law d U) {q : ℝ} (hq : q ≤ U) : U*S U q = U-q := by
  rw [S,min_eq_left hq]
  field_simp [h.pos.ne']
  <;> ring
theorem Mlinear (h : Law d U) (b : ℝ) : U*m d U b = U-A d*b := by
  rw [m]; field_simp [h.pos.ne'] <;> ring
theorem Mzero (d : Input) (U : ℝ) : m d U 0 = 1 := by simp [m]
theorem ble (h : Law d U) (g : offer d w) :
    0 ≤ B d U w ∧ B d U w < U ∧ w.credit*m d U (B d U w) = w.cash := by
  have vp' := vp h g
  have ap := Apos h
  have up' := up h g
  unfold B
  have he := (div_le_one vp').mpr g.2.1
  refine ⟨div_nonneg (mul_nonneg h.pos.le (sub_nonneg.mpr he)) ap.le,?_,?_⟩
  · rw [div_lt_iff ap]
    exact mul_lt_mul_of_pos_left ((sub_lt_self _ (div_pos up' vp')).trans_le (Ulimit h).1) h.pos
  · rw [m]
    field_simp [h.pos.ne',ap.ne',vp'.ne']
    <;> ring
theorem HN (h : Law d U) (g : offer d w) : H d U w ≤ N U w := by
  obtain ⟨hb,hu,eq⟩ := ble h g
  have he := Mlinear h (B d U w)
  have hq : Q d U w ≤ U*(1-w.cash) := by
    unfold Q
    have le := mul_le_mul_of_nonneg_right (Ulimit h).1 hb
    nlinarith only [congrArg (fun z => U*z) eq,congrArg (fun z => w.credit*z) he,
      mul_le_mul_of_nonneg_left le (vp h g).le]
  unfold H N
  nlinarith only [mul_le_mul_of_nonneg_left hq (up h g).le,Rnn h hb]


structure Station (d : Input) (U : ℝ) (w : Prices) (b y : ℝ) : Prop where
  bank0 : 0 ≤ b
  trade0 : 0 ≤ y
  before : b+w.credit*y < X d U w b + y
  finish : X d U w b + y < U
  positive : 0 < m d U b
  bank : S U (X d U w b + y)*m d U b = w.cash*S U (b+w.credit*y)
  trade : w.cash ≤ w.credit*m d U b
  exactTrade : 0 < y → w.credit*m d U b = w.cash

theorem allFund (h : Law d U) (g : offer d w) {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hmax : best d U w (fund d U w b y)) : Station d U w b y := by
  have z := zeroOK h g
  have hz := hmax.2 _ z.1
  rw [z.2,fundValue h g hb] at hz
  have v := vp h g
  have u := up h g
  have ge : b+w.credit*y < X d U w b+y ∧ b+w.credit*y < U := gains h hz
  have lt := (le_add_of_nonneg_right (mul_nonneg v.le hy) : b ≤ b+w.credit*y).trans_lt ge.2
  have le : ∀ i j, 0 ≤ i → 0 ≤ j → F d U w i j ≤ F d U w b y := by
    intro i j hi hj
    have m' := hmax.2 (fund d U w i j) (Or.inr ⟨i,j,hi,hj,rfl⟩)
    rwa [fundValue h g hb,fundValue h g hi] at m'
  have db := boundsD (derivB d w lt y) hb (fun i hi => le i y hi hy)
  have dy := boundsD (derivY d U w b y) hy (fun j hj => le b j hb hj)
  have st := (Spos h _).mpr ge.2
  have e : S U (X d U w b + y)*m d U b = w.cash*S U (b+w.credit*y) := by
    apply le_antisymm
    · have lo := sub_nonpos.mp db.1
      rw [← mul_div_assoc,div_le_iff u,mul_comm _ w.cash] at lo
      exact lo
    · rcases hb.eq_or_lt with he|hp
      · subst b
        rw [Mzero,mul_one]
        rcases hy.eq_or_lt with hy'|hy'
        · subst y
          rw [mul_zero,add_zero,add_zero,Szero h,mul_one,X,Rzero h,add_zero]
          have upper : ∀ q, 0 ≤ q → q ≤ d.cash/w.cash → C U w q ≤ C U w (d.cash/w.cash) := by
            intro q hq hq'
            have eq : free (d.cash/w.cash) = fund d U w 0 0 := by
              simp [free,fund,X,Rzero h]
            have hh := hmax.2 (free q) (Or.inl ⟨q,hq,hq',rfl⟩)
            rwa [← eq,freeValue h g hq',freeValue h g le_rfl] at hh
          exact sub_nonneg.mp (leftD (derivC U w _) (div_pos h.cash u) upper)
        · exact (mul_le_mul_of_nonneg_right g.2.1 st.le).trans_eq
            (sub_eq_zero.mp (dy.2 hy')).symm
      · have lo := sub_eq_zero.mp (db.2 hp)
        rw [← mul_div_assoc,div_eq_iff u.ne',mul_comm _ w.cash] at lo
        exact lo.ge
  have pos := mul_pos u st
  rw [← e] at pos
  have sq : 0 < S U (X d U w b+y) := lt_of_le_of_ne (Snn h _) (by
    intro hzero;rw [← hzero,zero_mul] at pos;exact lt_irrefl _ pos)
  have mp : 0 < m d U b := pos_of_mul_pos_right pos sq.le
  refine ⟨hb,hy,ge.1,(Spos h _).mp sq,mp,e,?_,?_⟩
  · apply le_of_mul_le_mul_right _ st
    rw [← e,mul_right_comm w.credit]
    exact mul_le_mul_of_nonneg_right (sub_nonpos.mp dy.1) mp.le
  · intro ht
    apply mul_right_cancel₀ st.ne'
    rw [← e,mul_right_comm w.credit,sub_eq_zero.mp (dy.2 ht)]


def Resid0 (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  d.cash ≥ N U w ∧ (a.quantity-U*(1-w.cash) = 0 ∧ a.cashQuantity-a.quantity = 0 ∧
  a.bankThreshold = 0 ∧ a.totalThreshold = 0) ∧ d.cash - w.cash*a.quantity ≥ 0
def ResidB (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  H d U w ≤ d.cash ∧ d.cash ≤ N U w ∧ (a.cashQuantity-a.quantity = 0 ∧
  a.totalThreshold-a.bankThreshold = 0 ∧ w.cash*a.quantity-d.cash-R d U a.bankThreshold = 0 ∧
  S U a.quantity*m d U a.bankThreshold - w.cash*S U a.bankThreshold = 0) ∧
  w.credit*m d U a.bankThreshold-w.cash ≥ 0
def Extra (d : Input) (U b : ℝ) := (d.cash+R d U b)/m d U b - b
def ResidT (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  d.cash ≤ H d U w ∧
  (w.credit*m d U a.bankThreshold-w.cash = 0 ∧ w.cash*a.cashQuantity-d.cash-R d U a.bankThreshold = 0 ∧
  w.credit*S U a.totalThreshold-S U a.quantity = 0) ∧ a.bankThreshold = B d U w ∧
  0 < m d U a.bankThreshold ∧
  (a.totalThreshold+Extra d U a.bankThreshold = w.credit*a.quantity ∧
  (a.totalThreshold+Extra d U a.bankThreshold)*S U a.totalThreshold = a.quantity*S U a.quantity)
def Ties (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  (d.cash = N U w → a.bankThreshold = 0 ∧ a.quantity-a.cashQuantity = 0) ∧
  (d.cash = H d U w → a.quantity-a.cashQuantity = 0 ∧ a.bankThreshold = B d U w)
def Bounds (d : Input) (U : ℝ) (a : Response) :=
  0 ≤ a.bankThreshold ∧ a.bankThreshold ≤ a.totalThreshold ∧ a.totalThreshold ≤ a.quantity ∧
  a.quantity ≤ U ∧ A d*a.bankThreshold ≤ U
def Regime (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  Bounds d U a ∧ Ties d U w a ∧ (w.cash = 1 → a = free 0) ∧
  (Resid0 d U w a ∨ ResidB d U w a ∨ ResidT d U w a)
theorem strictCash (h : Law d U) (g : offer d w) {q : ℝ} (hq : 0 ≤ q) (h' : q < d.cash/w.cash)
    (hm : best d U w (free q)) : Regime d U w (free q) := by
  have u := up h g
  have hh : ∀ r, 0 ≤ r → r ≤ d.cash/w.cash → C U w r ≤ C U w q := by
    intro r hr hr'
    have he := hm.2 (free r) (Or.inl ⟨r,hr,hr',rfl⟩)
    rwa [freeValue h g h'.le,freeValue h g hr'] at he
  have hr := rightD (derivC U w q) h' (fun r l t => hh r (hq.trans l) t)
  have hs : S U q = w.cash := by
    apply le_antisymm (sub_nonpos.mp hr)
    rcases hq.eq_or_lt with he|hp
    · rw [← he,Szero h]; exact g.2.1.trans g.2.2
    · exact sub_nonneg.mp (leftD (derivC U w q) hp (fun r l t => hh r l (t.trans h'.le)))
  have hl : q < U := (Spos h _).mp (hs.symm ▸ u)
  have eq : q = U*(1-w.cash) := by
    have e := Slinear h hl.le
    rw [hs] at e; linarith
  have lt : w.cash*q < d.cash := by rw [mul_comm]; exact (lt_div_iff u).mp h'
  have hn : N U w < d.cash := by unfold N; rw [eq] at lt; nlinarith only [lt]
  refine ⟨⟨le_rfl,le_rfl,hq,hl.le,by simp [free,h.pos.le]⟩,
    ⟨fun h1 => (hn.ne h1.symm).elim,fun h2 => (((HN h g).trans_lt hn).ne h2.symm).elim⟩,
    ?_,.inl ⟨hn.le,⟨sub_eq_zero.mpr eq,sub_self q,rfl,rfl⟩,sub_nonneg.mpr lt.le⟩⟩
  intro he; rw [eq,he,sub_self,mul_zero]
theorem boundB (h : Law d U) (g : offer d w) {b : ℝ}
    (he : w.cash ≤ w.credit*m d U b) : b ≤ B d U w := by
  have hm := (ble h g).2.2
  have l := le_of_mul_le_mul_left (hm.le.trans he) (vp h g)
  apply le_of_mul_le_mul_left _ (Apos h)
  linarith only [Mlinear h b,Mlinear h (B d U w),mul_le_mul_of_nonneg_left l h.pos.le]
theorem bankBounds (h : Law d U) (g : offer d w) {b : ℝ} (hs : Station d U w b 0) :
    H d U w ≤ d.cash ∧ d.cash ≤ N U w ∧
    (d.cash = N U w → b = 0) ∧ (d.cash = H d U w → b = B d U w) := by
  let q := X d U w b
  have u := up h g
  have v := vp h g
  have hb := hs.bank0
  have lt : q < U := by simpa [q] using hs.finish
  have hbt := boundB h g hs.trade
  obtain ⟨hb0,hu,eq⟩ := ble h g
  have bh := hbt.trans_lt hu
  have mb := hs.positive
  have e : S U q * m d U b = w.cash*S U b := by simpa [q] using hs.bank
  have eq0 : U*S U q = U-q := Slinear h lt.le
  have er : w.cash*q = d.cash + R d U b := xEq h g b
  have hi : q ≤ U*(1-w.cash) := by
    have ee : m d U b ≤ S U b := by
      apply le_of_mul_le_mul_left _ h.pos
      rw [Mlinear h,Slinear h bh.le]
      nlinarith only [mul_le_mul_of_nonneg_right (Ulimit h).1 hb]
    have he : w.cash ≤ S U q := by
      apply le_of_mul_le_mul_right _ mb
      rw [e];exact mul_le_mul_of_nonneg_left ee u.le
    nlinarith only [eq0,mul_le_mul_of_nonneg_left he h.pos.le]
  have lo : Q d U w ≤ q := by
    have cross : S U b*m d U (B d U w) ≤ S U (B d U w)*m d U b := by
      apply le_of_mul_le_mul_left _ (mul_pos h.pos h.pos)
      rw [mul_mul_mul_comm U U,mul_mul_mul_comm U U,Slinear h bh.le,Slinear h hu.le,
        Mlinear h,Mlinear h]
      nlinarith only [mul_nonneg (mul_nonneg h.pos.le (sub_nonneg.mpr (Ulimit h).1))
        (sub_nonneg.mpr hbt)]
    have he : S U q ≤ w.credit*S U (B d U w) := by
      apply le_of_mul_le_mul_right _ mb
      rw [e,← eq,mul_right_comm w.credit,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left cross v.le
    have he' := mul_le_mul_of_nonneg_left he h.pos.le
    rw [eq0,mul_left_comm,Slinear h hu.le] at he'
    unfold Q; linarith only [he']
  have inc (l : b < B d U w) : R d U b < R d U (B d U w) := by
    have mp : 0 < m d U (B d U w) := pos_of_mul_pos_right (eq.symm ▸ u) v.le
    have aux := add_pos (mul_pos h.pos mp) (mul_pos h.pos mb)
    rw [Mlinear h,Mlinear h] at aux
    rw [R,R,min_eq_left bh.le,min_eq_left hu.le,poly,poly]
    apply lt_of_mul_lt_mul_left _ (by linarith only [h.pos] : 0 ≤ 2*U)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by linarith only [h.pos] : 2*U ≠ 0),
      mul_div_cancel₀ _ (by linarith only [h.pos] : 2*U ≠ 0)]
    nlinarith only [mul_pos (sub_pos.mpr l) aux]
  have lower : H d U w ≤ d.cash ∧ (d.cash = H d U w → b = B d U w) := by
    unfold H
    rcases hbt.eq_or_lt with e'|l
    · rw [show R d U b = R d U (B d U w) from congrArg _ e'] at er
      exact ⟨by linarith only [er,mul_le_mul_of_nonneg_left lo u.le],fun _ => e'⟩
    · have hh : w.cash*Q d U w - R d U (B d U w) < d.cash := by
        linarith only [er,mul_le_mul_of_nonneg_left lo u.le,inc l]
      exact ⟨hh.le,fun hh' => (hh.ne hh'.symm).elim⟩
  have upper : w.cash*q ≤ N U w := by
    unfold N
    nlinarith only [mul_le_mul_of_nonneg_left hi u.le]
  refine ⟨lower.1,by linarith only [er,upper,Rnn h hb],?_,lower.2⟩
  intro he
  by_contra ne
  linarith only [er,upper,he,Rpos h (lt_of_le_of_ne hb (Ne.symm ne)) bh]


theorem tradeBounds (h : Law d U) (g : offer d w) {b y : ℝ} (hs : Station d U w b y) (hy : 0 < y) :
    d.cash < H d U w ∧ ResidT d U w (fund d U w b y) := by
  let q := X d U w b + y
  let t := b+w.credit*y
  have hq : q < U := hs.finish
  have ht : t < q := hs.before
  have mp := hs.positive
  have he := hs.exactTrade hy
  have hu := up h g
  have hv := vp h g
  have eq : b = B d U w := by
    have same := mul_left_cancel₀ hv.ne' (he.trans (ble h g).2.2.symm)
    apply mul_left_cancel₀ (Apos h).ne'
    linarith only [Mlinear h b,Mlinear h (B d U w),congrArg (fun z => U*z) same]
  have e : w.credit*S U t = S U q := by
    apply mul_right_cancel₀ mp.ne'
    rw [mul_right_comm,he]
    exact hs.bank.symm
  have ev : w.credit < 1 := by
    have h' : S U q < S U t := by
      apply lt_of_mul_lt_mul_left _ h.pos.le
      rw [Slinear h hq.le,Slinear h (ht.trans hq).le];linarith
    apply lt_of_mul_lt_mul_right _ (Snn h t)
    rw [one_mul,e];exact h'
  have eq' := congrArg (fun z => U*z) e
  change U*(w.credit*S U t) = U*S U q at eq'
  rw [mul_left_comm,Slinear h hq.le,Slinear h (ht.trans hq).le] at eq'
  have ll : X d U w b < Q d U w := by
    have lm : w.credit^2 < 1 := by nlinarith only [hv,ev]
    unfold Q
    rw [← eq]
    dsimp only [t,q] at eq'
    nlinarith only [eq',mul_pos hy (sub_pos.mpr lm)]
  have er := xEq h g b
  have lt : d.cash < H d U w := by
    unfold H
    rw [← eq]
    linarith only [er,mul_lt_mul_of_pos_left ll hu]
  have ex : t+Extra d U b = w.credit*q := by
    have hh : (d.cash+R d U b)/m d U b = w.credit*X d U w b := by
      rw [div_eq_iff mp.ne',mul_right_comm,he,er]
    dsimp only [Extra,t,q]
    rw [hh];ring
  exact ⟨lt,lt.le,⟨sub_eq_zero.mpr he,by simp only [fund,er];ring,sub_eq_zero.mpr e⟩,eq,mp,
    ex,by change (t + Extra d U b)*S U t = q*S U q;rw [ex,mul_comm w.credit,mul_assoc,e]⟩
theorem classifyFund (h : Law d U) (g : offer d w) {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hmax : best d U w (fund d U w b y)) : Regime d U w (fund d U w b y) := by
  have hs := allFund h g hb hy hmax
  have bound : Bounds d U (fund d U w b y) := by
    refine ⟨hb,le_add_of_nonneg_right (mul_nonneg (vp h g).le hy),hs.before.le,hs.finish.le,?_⟩
    change A d*b ≤ U
    linarith only [Mlinear h b,mul_pos h.pos hs.positive]
  have h1 : w.cash = 1 → fund d U w b y = free 0 := by
    intro he
    have h2 : w.credit = 1 := g.2.2.antisymm (he ▸ g.2.1)
    have hn := hs.bank
    have ht := hs.trade
    rw [he,h2,one_mul] at ht
    have h3 : b = 0 := by
      by_contra hne
      have lo := mul_pos (Apos h) (hb.lt_of_ne (Ne.symm hne))
      linarith only [lo,Mlinear h b,mul_le_mul_of_nonneg_left ht h.pos.le]
    have le : S U (X d U w b + y) < S U (b+w.credit*y) := by
      apply lt_of_mul_lt_mul_left _ h.pos.le
      rw [Slinear h hs.finish.le,Slinear h (hs.before.trans hs.finish).le]
      linarith only [hs.before]
    have h4 : m d U b = 1 := by rw [h3,Mzero]
    rw [he,one_mul,h4,mul_one] at hn
    exact (le.ne hn).elim
  rcases hy.eq_or_lt with he|hy
  · subst y
    obtain ⟨l,r,hN,hH⟩ := bankBounds h g hs
    have f := hs.bank
    rw [add_zero,mul_zero,add_zero] at f
    refine ⟨bound,?_,h1,.inr (.inl ?_)⟩
    · simp only [Ties,fund,add_zero,sub_self]
      exact ⟨fun e => ⟨hN e,trivial⟩,fun e => ⟨trivial,hH e⟩⟩
    · refine ⟨l,r,?_,sub_nonneg.mpr hs.trade⟩
      simp only [fund,add_zero,mul_zero,sub_self,xEq h g,f]
      exact ⟨trivial,trivial,by ring,trivial⟩
  · obtain ⟨l,ht⟩ := tradeBounds h g hs hy
    exact ⟨bound,⟨fun e => ((l.trans_le (HN h g)).ne e).elim,fun e => (l.ne e).elim⟩,
      h1,.inr (.inr ht)⟩
theorem classify (h : Law d U) (g : offer d w) {a : Response} (ha : best d U w a) :
    Regime d U w a := by
  rcases ha with ⟨ho,hh⟩
  rcases ho with ⟨q,hq,he,rfl⟩|⟨b,y,hb,hy,rfl⟩
  · rcases he.lt_or_eq with hl|e
    · exact strictCash h g hq hl ⟨Or.inl ⟨q,hq,he,rfl⟩,hh⟩
    · have eq : free q = fund d U w 0 0 := by simp [free,fund,X,Rzero h,e]
      rw [eq] at hh ⊢
      exact classifyFund h g le_rfl le_rfl ⟨Or.inr ⟨0,0,le_rfl,le_rfl,rfl⟩,hh⟩
  · exact classifyFund h g hb hy ⟨Or.inr ⟨b,y,hb,hy,rfl⟩,hh⟩


-- The serialized formulas recover the uniform endpoint from the demand
-- measure. Their integrals use that measure rather than Lebesgue measure.
def endpoint (d : Input) : ℝ :=
  sInf {x : ℝ | (∫ s, (if s ≤ x then (1:ℝ) else 0) ∂d.demand) = 1}
def surv (U x : ℝ) := 1 - min 1 (max 0 (x/U))
def paid (d : Input) (U x : ℝ) :=
  U * (∫ s, (if s ≥ 0 ∧ s ≤ x then surv U s else 0) ∂d.demand)
def bankPay (d : Input) (b s : ℝ) := if s < b then (1-d.bankLoss)*s else b
def tradePay (d : Input) (b t s : ℝ) :=
  if s < b then 0 else if s < t then (1-d.creditLoss)*(s-b) else t-b
def leader (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  w.cash*a.cashQuantity - d.cost*a.quantity +
  (1-d.creditLoss)*((a.totalThreshold-a.bankThreshold)^2/(2*U))+
    (a.totalThreshold-a.bankThreshold)*(1-a.totalThreshold/U)
theorem endpointEq (h : Law d U) : endpoint d = U := by
  have he : {x : ℝ | (∫ s, (if s ≤ x then (1:ℝ) else 0) ∂d.demand) = 1} = Ici U := by
    ext x
    have hh : (fun s => if s ≤ x then (1:ℝ) else 0) = (Iic x).indicator (fun _ => (1:ℝ)) := by
      funext s
      simp [Set.indicator]
    simp only [mem_setOf_eq,mem_Ici,hh,integral_indicator measurableSet_Iic,setIntegral_const,
      smul_eq_mul,mul_one,h.cdf]
    constructor
    · intro e
      by_contra! ht
      exact (max_lt zero_lt_one (min_lt_of_right_lt ((div_lt_one h.pos).mpr ht))).ne e
    · intro l
      rw [min_eq_left ((one_le_div h.pos).mpr l),max_eq_right zero_le_one]
  rw [endpoint,he,csInf_Ici]
theorem survEq (h : Law d U) {x : ℝ} (hx : 0 ≤ x) : surv U x = S U x := by
  rw [surv,max_eq_right (div_nonneg hx h.pos.le),S]
  rcases le_total x U with le|le
  · rw [min_eq_left le,min_eq_right ((div_le_one h.pos).mpr le)]
  · rw [min_eq_right le,div_self h.pos.ne',min_eq_left ((one_le_div h.pos).mpr le)]
theorem paidEq (h : Law d U) {x : ℝ} (hx : 0 ≤ x) : paid d U x = J U x := by
  have e : (fun s => if s ≥ 0 ∧ s ≤ x then surv U s else 0) =
      (Icc (0:ℝ) x).indicator (S U) := by
    funext s
    by_cases hh : 0 ≤ s ∧ s ≤ x
    · exact (if_pos hh).trans ((survEq h hh.1).trans (Set.indicator_of_mem (show s ∈ Icc 0 x from hh) (S U)).symm)
    · exact (if_neg hh).trans (Set.indicator_of_not_mem (show s ∉ Icc 0 x from hh) (S U)).symm
  have ei : Icc 0 x ∩ Ioc 0 U = Ioc 0 (min x U) := by
    ext r
    simp only [mem_inter_iff,mem_Icc,mem_Ioc,le_min_iff]
    exact ⟨fun h' => ⟨h'.2.1,h'.1.2,h'.2.2⟩,fun h' => ⟨⟨h'.1.le,h'.2.1⟩,h'.1,h'.2.2⟩⟩
  rw [paid,e,integral_indicator measurableSet_Icc,h.dist,Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc,ei,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h.pos.le),smul_eq_mul,← mul_assoc,mul_inv_cancel h.pos.ne',
    one_mul,← intervalIntegral.integral_of_le (le_min hx h.pos.le)]
  rcases le_total x U with l|l
  · rw [min_eq_left l];rfl
  · rw [min_eq_right l,Jsat h.pos l];rfl
theorem priority (h : Law d U) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ bankPay d b s ∧ 0 ≤ tradePay d b t s := by
  unfold bankPay tradePay
  split_ifs with h1 h2
  · exact ⟨mul_nonneg (sub_nonneg.mpr h.loss.2) hs,le_rfl⟩
  · exact ⟨hb,mul_nonneg (sub_nonneg.mpr h.creditRate.2) (sub_nonneg.mpr (le_of_not_gt h1))⟩
  · exact ⟨hb,sub_nonneg.mpr ht⟩
theorem expected (h : Law d U) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) (hu : t ≤ U) :
    (∫ s, tradePay d b t s ∂d.demand) =
      (1-d.creditLoss)*((t-b)^2/(2*U)) + (t-b)*(1-t/U) := by
  letI := h.prob
  letI : NoAtoms d.demand := by
    constructor
    intro s
    rw [h.dist,Measure.smul_apply,measure_singleton,smul_zero]
  let g := fun s : ℝ => (1-d.creditLoss)*(s-b)
  have eq : tradePay d b t = (fun s => (Ico b t).indicator g s + (Ici t).indicator (fun _ => t-b) s) := by
    funext s
    by_cases h1 : s < b
    · simp [tradePay,h1,Set.indicator,h1.not_le,(h1.trans_le ht).not_le]
    by_cases h2 : s < t
    · simp [tradePay,h1,h2,Set.indicator,h2.not_le,not_lt.mp h1,g]
    · simp [tradePay,h1,h2,Set.indicator,not_lt.mp h2]
  have hg : Continuous g := continuous_const.mul (continuous_id.sub continuous_const)
  have hi : IntegrableOn g (Ico b t) d.demand :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hl : Integrable (fun _ : ℝ => t-b) d.demand := integrable_const _
  rw [eq,integral_add (hi.integrable_indicator measurableSet_Ico) (hl.indicator measurableSet_Ici),
    integral_indicator measurableSet_Ico,integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    setIntegral_const,smul_eq_mul]
  dsimp only [g]
  rw [integral_mul_left,h.credit hb ht hu]
  have he : (d.demand (Ioi t)).toReal = 1-t/U := by
    have hz := h.surv (hb.trans ht)
    rw [S,min_eq_left hu] at hz
    exact hz
  rw [he,mul_comm (1-t/U)]
theorem objective (h : Law d U) (w : Prices) {a : Response} (hb : Bounds d U a) :
    leader d U w a = refsupplier d w a := by
  obtain ⟨l,r,g,m',_⟩ := hb
  have ht := l.trans r
  have hu := g.trans m'
  have he := h.surv ht
  rw [S,min_eq_left hu] at he
  unfold leader
  change _ = -d.cost*a.quantity + w.cash*a.cashQuantity +
    (1-d.creditLoss)*(∫ s in Ioc a.bankThreshold a.totalThreshold, s-a.bankThreshold ∂d.demand) +
    (a.totalThreshold-a.bankThreshold)*refsurvival d a.totalThreshold
  rw [he,h.credit l r hu]
  ring


abbrev Rate := ℝ × ℝ
abbrev RawResponse := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Label := ℝ × ℝ × ℝ
abbrev Data := Rate × (Rate → RawResponse) × Label
def prices (r : Rate) : Prices := ⟨r.1,r.2⟩
def resp (a : RawResponse) : Response := ⟨a.1,a.2.1,a.2.2.2.1,a.2.2.2.2⟩
abbrev yOf (a : RawResponse) := a.2.2.1
def pack (a : Response) : RawResponse :=
  (a.quantity,a.cashQuantity,a.quantity-a.cashQuantity,a.bankThreshold,a.totalThreshold)
def nonneg (a : RawResponse) :=
  0 ≤ (resp a).quantity ∧ 0 ≤ (resp a).cashQuantity ∧ 0 ≤ yOf a ∧ 0 ≤ (resp a).bankThreshold ∧
  0 ≤ (resp a).totalThreshold
def possible (d : Input) (U : ℝ) (w : Prices) (e : RawResponse) :=
  let a := resp e
  nonneg e ∧ (0 ≤ a.cashQuantity ∧ a.cashQuantity ≤ a.quantity) ∧
  yOf e = a.quantity-a.cashQuantity ∧ a.totalThreshold = a.bankThreshold+w.credit*yOf e ∧
  ((w.cash*a.cashQuantity < d.cash ∧ yOf e = 0 ∧ a.bankThreshold = 0) ∨
   (d.cash ≤ w.cash*a.cashQuantity ∧ w.cash*a.cashQuantity-d.cash = R d U a.bankThreshold))
def measureP (d : Input) (U : ℝ) (w : Prices) (a : Response) :=
  if w.cash*a.cashQuantity < d.cash then paid d U a.quantity - w.cash*a.quantity
  else paid d U a.quantity - paid d U a.totalThreshold - d.cash
def selected (d : Input) (U : ℝ) (w : Prices) (e : RawResponse) :=
  possible d U w e ∧ ∀ f, possible d U w f → measureP d U w (resp f) ≤ measureP d U w (resp e)
def marks (d : Input) (U : ℝ) (w : Prices) (a : Response) (l : Label) :=
  ((l.1 = 0 ∨ l.1 = 1) ∧ (l.2.1 = 0 ∨ l.2.1 = 1) ∧ (l.2.2 = 0 ∨ l.2.2 = 1) ∧ l.1+l.2.1+l.2.2 = 1) ∧
  (l.1=1 → Resid0 d U w a) ∧
  (l.2.1=1 → H d U w ≤ d.cash ∧ d.cash ≤ N U w ∧ (a.cashQuantity-a.quantity = 0 ∧
    a.totalThreshold-a.bankThreshold = 0 ∧ w.cash*a.quantity-d.cash-R d U a.bankThreshold = 0 ∧
    surv U a.quantity*m d U a.bankThreshold - w.cash*surv U a.bankThreshold = 0) ∧
    w.credit*m d U a.bankThreshold-w.cash ≥ 0) ∧
  (l.2.2=1 → d.cash ≤ H d U w ∧
    (w.credit*m d U a.bankThreshold-w.cash = 0 ∧ w.cash*a.cashQuantity-d.cash-R d U a.bankThreshold = 0 ∧
    w.credit*surv U a.totalThreshold-surv U a.quantity = 0) ∧ a.bankThreshold = B d U w ∧
    0 < m d U a.bankThreshold ∧
    (0 < m d U a.bankThreshold → a.totalThreshold+Extra d U a.bankThreshold = w.credit*a.quantity ∧
    (a.totalThreshold+Extra d U a.bankThreshold)*surv U a.totalThreshold = a.quantity*surv U a.quantity))
def rows (d : Input) (U : ℝ) (x : Data) :=
  let w := prices x.1
  let e := x.2.1 x.1
  let a := resp e
  offer d w ∧
  (0 ≤ 1-w.cash/w.credit ∧ 1-w.cash/w.credit < 1) ∧
  (∀ u v, offer d ⟨u,v⟩ → ∀ f, possible d U ⟨u,v⟩ f →
    let c := max (u*(resp f).cashQuantity-d.cash) 0
    0 ≤ c ∧ (0 < c → ((resp f).bankThreshold-c)/c = ((resp f).bankThreshold-c)/c)) ∧
  (∀ u v, offer d ⟨u,v⟩ → selected d U ⟨u,v⟩ (x.2.1 (u,v))) ∧
  (nonneg e ∧ measureP d U w a = measureP d U w a) ∧
  Bounds d U a ∧
  (∀ s, 0 ≤ s ∧ s ≤ U → 0 ≤ bankPay d a.bankThreshold s ∧
    0 ≤ tradePay d a.bankThreshold a.totalThreshold s) ∧
  (0 ≤ B d U w ∧ B d U w < U ∧ (0 ≤ Q d U w ∧ Q d U w ≤ U) ∧ 0 ≤ N U w ∧ H d U w ≤ N U w) ∧
  ((x.2.2.1 = 0 ∨ x.2.2.1 = 1) ∧ (x.2.2.2.1 = 0 ∨ x.2.2.2.1 = 1) ∧
    (x.2.2.2.2 = 0 ∨ x.2.2.2.2 = 1) ∧ x.2.2.1+x.2.2.2.1+x.2.2.2.2 = 1) ∧
  (x.2.2.1=1 → Resid0 d U w a) ∧
  (x.2.2.2.1=1 → H d U w ≤ d.cash ∧ d.cash ≤ N U w ∧ (a.cashQuantity-a.quantity = 0 ∧
    a.totalThreshold-a.bankThreshold = 0 ∧ w.cash*a.quantity-d.cash-R d U a.bankThreshold = 0 ∧
    surv U a.quantity*m d U a.bankThreshold - w.cash*surv U a.bankThreshold = 0) ∧
    w.credit*m d U a.bankThreshold-w.cash ≥ 0) ∧
  (x.2.2.2.2=1 → d.cash ≤ H d U w ∧
    (w.credit*m d U a.bankThreshold-w.cash = 0 ∧ w.cash*a.cashQuantity-d.cash-R d U a.bankThreshold = 0 ∧
    w.credit*surv U a.totalThreshold-surv U a.quantity = 0) ∧ a.bankThreshold = B d U w ∧
    0 < m d U a.bankThreshold ∧
    (0 < m d U a.bankThreshold → a.totalThreshold+Extra d U a.bankThreshold = w.credit*a.quantity ∧
    (a.totalThreshold+Extra d U a.bankThreshold)*surv U a.totalThreshold = a.quantity*surv U a.quantity)) ∧
  ((d.cash = N U w → a.bankThreshold = 0 ∧ yOf e = 0) ∧
   (d.cash = H d U w → yOf e = 0 ∧ a.bankThreshold = B d U w)) ∧
  (leader d U w a = (w.cash*a.cashQuantity - d.cost*a.quantity) +
    (∫ s, tradePay d a.bankThreshold a.totalThreshold s ∂d.demand)) ∧
  (w.cash=1 → w.credit = 1 ∧ a.quantity = 0 ∧ a.cashQuantity = 0 ∧ yOf e = 0 ∧
    a.bankThreshold = 0 ∧ a.totalThreshold = 0 ∧ leader d U w a = 0 ∧ measureP d U w a = 0)
set_option maxHeartbeats 650000 in
theorem verbatim (p : GParam) (d : Input) (x : Data) :
    ((submitted p).feasible d x ↔ rows d (endpoint d) x) ∧
    (submitted p).observe d x = (⟨prices x.1,resp (x.2.1 x.1)⟩ : Plan) ∧
    (submitted p).value d x = leader d (endpoint d) (prices x.1) (resp (x.2.1 x.1)) := ⟨Iff.rfl,rfl,rfl⟩


theorem packing (h : Law d U) (g : offer d w) {a : Response} (ha : options d U w a) :
    possible d U w (pack a) := by
  obtain ⟨hx,hq,hb,ht,hr⟩ := (full h g a).mp ha
  have hy := sub_nonneg.mpr hq
  have hn : 0 ≤ a.totalThreshold := by
    rw [ht]
    exact add_nonneg hb (mul_nonneg (vp h g).le hy)
  refine ⟨⟨hx.trans hq,hx,hy,hb,hn⟩,⟨hx,hq⟩,rfl,ht,?_⟩
  rcases hr with ⟨hl,he,he'⟩|hh
  · exact Or.inl ⟨hl,sub_eq_zero.mpr he,he'⟩
  · exact Or.inr hh
theorem unpack (h : Law d U) (g : offer d w) {e : RawResponse} (he : possible d U w e) :
    options d U w (resp e) := by
  obtain ⟨hn,hq,hy,ht,hr⟩ := he
  rw [full h g]
  refine ⟨hq.1,hq.2,hn.2.2.2.1,by rw [ht,hy],?_⟩
  rcases hr with ⟨hl,he,he'⟩|hh
  · exact Or.inl ⟨hl,sub_eq_zero.mp (hy.symm.trans he),he'⟩
  · exact Or.inr hh
theorem pricePay (h : Law d U) {a : RawResponse} (ha : possible d U w a) :
    measureP d U w (resp a) = P d U w (resp a) := by
  rw [measureP,paidEq h ha.1.1,paidEq h ha.1.2.2.2.2];rfl
theorem selectPack (h : Law d U) (g : offer d w) {a : Response} (ha : best d U w a) :
    selected d U w (pack a) := by
  have he := packing h g ha.1
  refine ⟨he,?_⟩
  intro z hz
  rw [pricePay h hz,pricePay h he]
  exact ha.2 _ (unpack h g hz)
theorem selectRead (h : Law d U) (g : offer d w) {a : RawResponse} (ha : selected d U w a) :
    best d U w (resp a) := by
  refine ⟨unpack h g ha.1,?_⟩
  intro z hz
  have hp := packing h g hz
  have hh := ha.2 _ hp
  rw [pricePay h ha.1,pricePay h hp] at hh
  exact hh
theorem labels (h : Law d U) {a : Response} (ha : Regime d U w a) :
    ∃ l, marks d U w a l := by
  obtain ⟨⟨hb,ht,hq,_⟩,_,_,hs⟩ := ha
  have hl := hb.trans ht
  have hr := hl.trans hq
  rcases hs with s|s|s
  · refine ⟨(1,0,0),?_⟩
    simpa [marks] using s
  · refine ⟨(0,1,0),?_⟩
    simpa [marks,survEq h hb,survEq h hl,survEq h hr,ResidB] using s
  · refine ⟨(0,0,1),?_⟩
    simp only [marks,survEq h hb,survEq h hl,survEq h hr]
    refine ⟨by norm_num,by norm_num,by norm_num,fun _ =>
      ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,fun _ => s.2.2.2.2⟩⟩
theorem policy (h : Law d U) (g : offer d w) {a : Response} (ha : best d U w a) :
    ∃ y : Rate → RawResponse, y (w.cash,w.credit) = pack a ∧
      ∀ u v, offer d ⟨u,v⟩ → selected d U ⟨u,v⟩ (y (u,v)) := by
  let y := fun r : Rate => if r = (w.cash,w.credit) then pack a else
    if gr : offer d (prices r) then pack (Classical.choose (bestExists h gr)) else pack (free 0)
  refine ⟨y,by simp [y],?_⟩
  intro u v hh
  by_cases e : (u,v) = (w.cash,w.credit)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [y,if_pos rfl]
    exact selectPack h g ha
  · have gg : offer d (prices (u,v)) := hh
    dsimp only [y]
    rw [if_neg e,dif_pos gg]
    exact selectPack h gg (Classical.choose_spec (bestExists h gg))


theorem omittedZeros (h : Law d U) (g : offer d w) {a : Response} (ha : Regime d U w a) :
    w.cash=1 → w.credit = 1 ∧ a.quantity = 0 ∧ a.cashQuantity = 0 ∧ a.quantity-a.cashQuantity = 0 ∧
    a.bankThreshold = 0 ∧ a.totalThreshold = 0 ∧ leader d U w a = 0 ∧ measureP d U w a = 0 := by
  intro hu
  have e := ha.2.2.1 hu
  have hv := g.2.2.antisymm (hu ▸ g.2.1)
  have hp := pricePay h (packing h g (zeroOK h g).1)
  change measureP d U w (free 0) = P d U w (free 0) at hp
  rw [e,hp,(zeroOK h g).2]
  simp [free,leader,hv]
theorem prepareRows (h : Law d U) (g : offer d w) {a : Response} (ha : best d U w a) :
    ∃ x : Data, rows d U x ∧ prices x.1 = w ∧ resp (x.2.1 x.1) = a := by
  have hr := classify h g ha
  obtain ⟨l,hl⟩ := labels h hr
  obtain ⟨y,hy,hm⟩ := policy h g ha
  let x : Data := ((w.cash,w.credit),y,l)
  have h1 := up h g
  have h2 := vp h g
  have h3 := (packing h g ha.1).1
  obtain ⟨hb,ht,_⟩ := ble h g
  have de := sub_nonneg.mpr g.2.2
  have q0 : 0 ≤ Q d U w := add_nonneg (mul_nonneg h.pos.le de) (mul_nonneg h2.le hb)
  have q1 : Q d U w ≤ U := by
    unfold Q; nlinarith only [mul_le_mul_of_nonneg_left ht.le h2.le]
  have n0 : 0 ≤ N U w := mul_nonneg (mul_nonneg h.pos.le h1.le) (sub_nonneg.mpr (g.2.1.trans g.2.2))
  refine ⟨x,?_,rfl,?_⟩
  · dsimp only [x,rows]
    rw [hy]
    refine ⟨g,⟨sub_nonneg.mpr ((div_le_one h2).mpr g.2.1),sub_lt_self _ (div_pos h1 h2)⟩,
      fun _ _ _ _ _ => ⟨le_max_right _ _,fun _ => rfl⟩,hm,⟨h3,rfl⟩,hr.1,?_,
      ⟨hb,ht,⟨q0,q1⟩,n0,HN h g⟩,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,hr.2.1,?_,omittedZeros h g hr⟩
    · exact fun s hs => priority h hr.1.1 hr.1.2.1 hs.1
    · change leader d U w a = (w.cash*a.cashQuantity - d.cost*a.quantity) +
        (∫ s, tradePay d a.bankThreshold a.totalThreshold s ∂d.demand)
      rw [expected h hr.1.1 hr.1.2.1 (hr.1.2.2.1.trans hr.1.2.2.2.1),leader,add_assoc]
  · dsimp only [x]
    rw [hy]; rfl
theorem soundRows (h : Law d U) (x : Data) (hx : rows d U x) :
    offer d (prices x.1) ∧ publicBest d (prices x.1) (resp (x.2.1 x.1)) ∧
    Bounds d U (resp (x.2.1 x.1)) := by
  have g := hx.1
  have hs : selected d U (prices x.1) (x.2.1 x.1) := hx.2.2.2.1 x.1.1 x.1.2 g
  exact ⟨g,(bestEq h g _).mp (selectRead h g hs),hx.2.2.2.2.2.1⟩

end Credit
open Credit

-- All admissible uniform demand laws and all prices, with the original public
-- feasibility test and the frozen submission, no change of domain or witness.
theorem effective {p : GParam} (d : Input) (hd : (gold p).accepts d) (z : Plan) (v : ℝ) :
    (∃ x : Data, (submitted p).feasible d x ∧ (submitted p).observe d x = z ∧ (submitted p).value d x = v) ↔
    (gold p).feasible d z ∧ (gold p).value d z = v := by
  obtain ⟨U,h⟩ := lawExists hd
  constructor
  · rintro ⟨x,hx,he,hv⟩
    rw [(verbatim p d x).1,endpointEq h] at hx
    rw [(verbatim p d x).2.1] at he
    rw [(verbatim p d x).2.2,endpointEq h] at hv
    subst z
    obtain ⟨g,hb,hc⟩ := soundRows h x hx
    exact ⟨⟨g.1,g.2.1,g.2.2,hb⟩,(objective h (prices x.1) hc).symm.trans hv⟩
  · rintro ⟨hf,hv⟩
    have g : offer d z.prices := ⟨hf.1,hf.2.1,hf.2.2.1⟩
    have ha := (bestEq h g z.response).mpr hf.2.2.2
    obtain ⟨x,hx,he,hr⟩ := prepareRows h g ha
    refine ⟨x,?_,?_,?_⟩
    · rwa [(verbatim p d x).1,endpointEq h]
    · rw [(verbatim p d x).2.1,he,hr]
    · rw [(verbatim p d x).2.2,endpointEq h,he,hr,objective h _ (classify h g ha).1]
      exact hv
end
#print axioms effective
#print axioms Credit.classify
#print axioms Credit.bestExists
#print axioms Credit.verbatim

#check effective

#check effective
#check Credit.classify
#check Credit.bestExists
#check Credit.verbatim
