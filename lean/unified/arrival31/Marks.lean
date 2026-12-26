import Reverse
import MarkKernel
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Live491
open ArrivalLearning MeasureTheory Set Classical
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option autoImplicit false
variable {p : Parameter} (d : Input p) {r : Realization p}

/-! Separate the first mark in the actual arrival process. Expectations are
nonnegative extended-real integrals, including for the negative revenue part.
The clock and stock identities do not require a bound on the price. -/

abbrev Mark := ℝ × ℝ
/-- Revenue on the last arrival of a fixed mark path, times the joint density. -/
def contribution (r : Realization p) (sign h : ℝ) (s : State) {n : ℕ}
    (m : Fin n → Mark) : ℝ≥0∞ :=
  (∏ j, markDensity d (m j)) * ENNReal.ofReal (sign *
    ((List.ofFn m).foldl (afterArrival d r h) s).lastReceipt)

/-- Partial expectation at arrival n + 1, conditional on hidden intensity and initial state. -/
def term (r : Realization p) (sign h : ℝ) (s : State) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ m : Fin (n+1) → Mark, contribution d r sign h s m
def future (r : Realization p) (sign h : ℝ) (s : State) :=
  ∑' n : ℕ, term d r sign h s n

variable {α : Type} [MeasurableSpace α]
/-- The four coordinates are observable without introducing any new model requirements. -/
structure StateObs (s : α → State) : Prop where
  sold : Measurable fun a => (s a).sold
  elapsed : Measurable fun a => (s a).elapsed
  exposure : Measurable fun a => (s a).exposure
  receipt : Measurable fun a => (s a).lastReceipt

theorem StateObs.const (s : State) : StateObs (fun _ : α => s) :=
  ⟨measurable_const,measurable_const,measurable_const,measurable_const⟩

theorem StateObs.comp {s : α → State} (hs : StateObs s)
    {β : Type} [MeasurableSpace β] {f : β → α} (hf : Measurable f) :
    StateObs (fun t => s (f t)) :=
  ⟨hs.sold.comp hf,hs.elapsed.comp hf,hs.exposure.comp hf,hs.receipt.comp hf⟩

private theorem pickNat {β : Type} [MeasurableSpace β] (j : α → ℕ) (f : ℕ → α → β)
    (hj : Measurable j) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun a => f (j a) a) := by
  intro b hb
  have e : (fun a => f (j a) a) ⁻¹' b =
      ⋃ i : ℕ, (j ⁻¹' {i}) ∩ (f i ⁻¹' b) := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun i => (hj (measurableSet_singleton i)).inter (hf i hb)

private theorem pickState (j : α → ℕ) (f : ℕ → α → State)
    (hj : Measurable j) (hf : ∀ i, StateObs (f i)) :
    StateObs (fun a => f (j a) a) :=
  ⟨pickNat j (fun i a => (f i a).sold) hj (fun i => (hf i).sold),
   pickNat j (fun i a => (f i a).elapsed) hj (fun i => (hf i).elapsed),
   pickNat j (fun i a => (f i a).exposure) hj (fun i => (hf i).exposure),
   pickNat j (fun i a => (f i a).lastReceipt) hj (fun i => (hf i).receipt)⟩

private theorem chooseState {b : α → Prop} (hb : MeasurableSet {a | b a})
    {f g : α → State} (hf : StateObs f) (hg : StateObs g) :
    StateObs (fun a => if b a then f a else g a) := by
  constructor <;> simp only [apply_ite State.sold,apply_ite State.elapsed,
    apply_ite State.exposure,apply_ite State.lastReceipt]
  · exact Measurable.ite hb hf.sold hg.sold
  · exact Measurable.ite hb hf.elapsed hg.elapsed
  · exact Measurable.ite hb hf.exposure hg.exposure
  · exact Measurable.ite hb hf.receipt hg.receipt

theorem markObs (hr : admissible d r) {s : α → State} (hs : StateObs s)
    {h : α → ℝ} (hh : Measurable h) {m : α → Mark} (hm : Measurable m) :
    StateObs (fun a => afterArrival d r (h a) (s a) (m a)) := by
  let f := fun (j : ℕ) (a : α) =>
      afterArrival d r (h a) {s a with sold := j} (m a)
  apply pickState (fun a => (s a).sold) f hs.sold
  intro j
  have duration := hm.fst.div hh
  have t := hs.elapsed.add duration
  by_cases hj : j < p.units
  · let i : Fin p.units := ⟨j,hj⟩
    have b := (hr i).2.1.comp (hs.exposure.prod_mk duration)
    have v := (hr i).1.comp b
    simp only [f,afterArrival,dif_pos hj]
    apply chooseState (measurableSet_le v hm.snd)
    · exact ⟨measurable_const,t,b,(Real.measurable_exp.comp (measurable_const.mul t)).mul v⟩
    · exact ⟨measurable_const,t,b,measurable_const⟩
  · simp only [f,afterArrival,dif_neg hj]
    exact ⟨measurable_const,t,hs.exposure,measurable_const⟩

private theorem walkObs (hr : admissible d r) {s : α → State} (hs : StateObs s)
    {h : α → ℝ} (hh : Measurable h) {n : ℕ} {m : α → Fin n → Mark} (hm : Measurable m) :
    StateObs (fun a => (List.ofFn (m a)).foldl (afterArrival d r (h a)) (s a)) := by
  induction n generalizing s with
  | zero => simpa only [List.ofFn_zero,List.foldl_nil] using hs
  | succ n ih =>
    simp only [List.ofFn_succ,List.foldl_cons]
    apply ih (markObs d hr hs hh (hm.eval (a:=0)))
    exact measurable_pi_lambda _ (fun i => hm.eval)

theorem markDensity_obs : Measurable (markDensity d) := by
  have e : MeasurableSet {z : Mark | 0 ≤ z.1 ∧ 0 ≤ z.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  exact Measurable.ite e ((((Real.measurable_exp.comp measurable_fst.neg).mul measurable_const).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_snd))).ennreal_ofReal) measurable_const

theorem measurable_contribution (hr : admissible d r) (sign : ℝ)
    {s : α → State} (hs : StateObs s) {h : α → ℝ} (hh : Measurable h)
    {n : ℕ} {m : α → Fin n → Mark} (hm : Measurable m) :
    Measurable (fun a => contribution d r sign (h a) (s a) (m a)) := by
  apply Measurable.mul
  · apply Finset.measurable_prod
    exact fun i _ => (markDensity_obs d).comp hm.eval
  · exact (measurable_const.mul (walkObs d hr hs hh hm).receipt).ennreal_ofReal

theorem measurable_term (hr : admissible d r) (sign : ℝ)
    {s : α → State} (hs : StateObs s) {h : α → ℝ} (hh : Measurable h) (n : ℕ) :
    Measurable (fun a => term d r sign (h a) (s a) n) := by
  unfold term
  apply Measurable.lintegral_prod_right
  exact measurable_contribution d hr sign (hs.comp measurable_fst) (hh.comp measurable_fst) measurable_snd

theorem measurable_future (hr : admissible d r) (sign : ℝ)
    {s : α → State} (hs : StateObs s) {h : α → ℝ} (hh : Measurable h) :
    Measurable (fun a => future d r sign (h a) (s a)) :=
  Measurable.ennreal_tsum (fun n => measurable_term d hr sign hs hh n)

theorem future_measurable (hr : admissible d r) (sign : ℝ) (n : ℕ) :
    Measurable (fun a : ℝ × ℝ => future d r sign a.1 ⟨n,0,a.2,0⟩) :=
  measurable_future d hr sign (s := fun a : ℝ × ℝ => ⟨n,0,a.2,0⟩) (h := Prod.fst) ⟨measurable_const,measurable_const,measurable_snd,measurable_const⟩ measurable_fst

theorem term_zero (r : Realization p) (sign h : ℝ) (s : State) :
    term d r sign h s 0 = ∫⁻ z, markDensity d z *
      ENNReal.ofReal (sign * (afterArrival d r h s z).lastReceipt) := by
  let F := fun z => markDensity d z * ENNReal.ofReal (sign * (afterArrival d r h s z).lastReceipt)
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Mark)
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_piUnique (π:=fun _ : Fin 1 => Mark) (fun _ => volume)
  refine Eq.trans ?_ (hmp.lintegral_comp_emb e.measurableEmbedding F)
  unfold term
  apply lintegral_congr
  intro m
  change contribution d r sign h s m = F (m 0)
  simp [contribution, F, List.ofFn_succ]

theorem term_step (hr : admissible d r) (sign h : ℝ) (s : State) (n : ℕ) :
    term d r sign h s (n+1) = ∫⁻ z, markDensity d z *
      term d r sign h (afterArrival d r h s z) n := by
  let F := fun z : Mark × (Fin (n+1) → Mark) =>
    markDensity d z.1 * contribution d r sign h (afterArrival d r h s z.1) z.2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Mark) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (α:=fun _ : Fin (n+2) => Mark) (fun _ => volume) 0
  have hf : Measurable F :=
    ((markDensity_obs d).comp measurable_fst).mul
      (measurable_contribution d hr sign
        (markObs d hr (StateObs.const s) measurable_const measurable_fst)
        measurable_const measurable_snd)
  refine Eq.trans ?_ ((hmp.lintegral_comp hf).trans ?_)
  · unfold term
    apply lintegral_congr
    intro m
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.extractNth, Fin.zero_succAbove, F]
    unfold contribution
    rw [Fin.prod_univ_succ,List.ofFn_succ,List.foldl_cons,mul_assoc]
  · rw [lintegral_prod _ hf.aemeasurable]
    apply lintegral_congr
    intro z
    exact lintegral_const_mul' (markDensity d z)
      (fun m : Fin (n+1) → Mark => contribution d r sign h (afterArrival d r h s z) m)
      (by unfold markDensity;split <;> simp)

theorem future_step (hr : admissible d r) (sign h : ℝ) (s : State) :
    future d r sign h s = ∫⁻ z, markDensity d z *
      (ENNReal.ofReal (sign * (afterArrival d r h s z).lastReceipt) +
        future d r sign h (afterArrival d r h s z)) := by
  have hs : StateObs (fun z : Mark => afterArrival d r h s z) :=
    markObs d hr (StateObs.const s) measurable_const measurable_id
  have hm (n : ℕ) : Measurable (fun z => markDensity d z *
      term d r sign h (afterArrival d r h s z) n) :=
    (markDensity_obs d).mul (measurable_term d hr sign hs measurable_const n)
  have hx : Measurable (fun z => markDensity d z *
      ENNReal.ofReal (sign * (afterArrival d r h s z).lastReceipt)) :=
    (markDensity_obs d).mul (measurable_const.mul hs.receipt).ennreal_ofReal
  calc
    _ = term d r sign h s 0 + ∑' n, term d r sign h s (n+1) :=
      tsum_eq_zero_add' ENNReal.summable
    _ = (∫⁻ z, markDensity d z * ENNReal.ofReal
         (sign * (afterArrival d r h s z).lastReceipt)) +
       ∑' n, ∫⁻ z, markDensity d z * term d r sign h (afterArrival d r h s z) n := by
        simp only [term_zero, term_step d hr]
    _ = _ := by
      rw [← lintegral_tsum (fun n => (hm n).aemeasurable), ← lintegral_add_left hx]
      apply lintegral_congr
      intro z
      rw [ENNReal.tsum_mul_left, mul_add]
      rfl

private def shiftClock (t : ℝ) (s : State) : State :=
  ⟨s.sold, t + s.elapsed, s.exposure, Real.exp (-d.discount*t) * s.lastReceipt⟩

private theorem after_clock (r : Realization p) (h : ℝ) (sold : ℕ) (t a c : ℝ) (m : Mark) :
    afterArrival d r h ⟨sold,t,a,c⟩ m =
      shiftClock d t (afterArrival d r h ⟨sold,0,a,0⟩ m) := by
  by_cases hs : sold < p.units
  · simp only [afterArrival, dif_pos hs, zero_add]
    split <;> simp [shiftClock, mul_add, Real.exp_add, mul_assoc]
  · simp [afterArrival, hs, shiftClock]

theorem term_clock (hr : admissible d r) (sign h : ℝ) (sold : ℕ) (t a c : ℝ) (n : ℕ) :
    term d r sign h ⟨sold,t,a,c⟩ n =
    ENNReal.ofReal (Real.exp (-d.discount*t)) * term d r sign h ⟨sold,0,a,0⟩ n := by
  induction n generalizing sold t a c with
  | zero =>
    rw [term_zero,term_zero,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    rw [after_clock d r h sold t a c z]
    simp only [shiftClock]
    rw [mul_left_comm sign, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
  | succ n ih =>
    rw [term_step d hr, term_step d hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    rw [after_clock d r h sold t a c z, mul_left_comm]
    congr 1
    generalize afterArrival d r h ⟨sold,0,a,0⟩ z = s
    rcases s with ⟨j,v,b,k⟩
    simp only [shiftClock]
    rw [ih j (t+v) b _, ih j v b k, mul_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

theorem term_empty (hr : admissible d r) (sign h : ℝ) (s : State) (hs : p.units ≤ s.sold)
    (n : ℕ) : term d r sign h s n = 0 := by
  induction n generalizing s with
  | zero =>
    rw [term_zero]
    simp [afterArrival, not_lt.mpr hs]
  | succ n ih =>
    rw [term_step d hr]
    have e : ∀ z, term d r sign h (afterArrival d r h s z) n = 0 :=
      fun z => ih _ (by simp [afterArrival, not_lt.mpr hs,hs])
    simp [e]

theorem future_clock (hr : admissible d r) (sign h : ℝ) (sold : ℕ) (t a c : ℝ) :
    future d r sign h ⟨sold,t,a,c⟩ =
    ENNReal.ofReal (Real.exp (-d.discount*t)) * future d r sign h ⟨sold,0,a,0⟩ := by
  unfold future
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (term_clock d hr sign h sold t a c)

theorem future_empty (hr : admissible d r) (sign h : ℝ) (s : State) (hs : p.units ≤ s.sold) :
    future d r sign h s = 0 := by
  simp [future,term_empty d hr sign h s hs]

def q (r : Realization p) (i : Fin p.units) (a : ℝ) : ℝ :=
  Real.exp (-d.willingnessRate * max (r.price i a) 0)

def T (r : Realization p) (sign h : ℝ) (i : Fin p.units) (n : ℕ) (a : ℝ) :=
  term d r sign h ⟨i.val,0,a,0⟩ n

def A (r : Realization p) (sign h : ℝ) (i : Fin p.units) (n : ℕ) (a : ℝ) : ℝ≥0∞ :=
  match n with
  | 0 => ENNReal.ofReal (sign * r.price i a)
  | k+1 => term d r sign h ⟨i.val+1,0,a,0⟩ k

theorem T_zero (hr : admissible d r) (sign h : ℝ) (hh : 0 < h)
    (i : Fin p.units) (a : ℝ) :
    T d r sign h i 0 a = ∫⁻ u in Ioi (0:ℝ),
      ENNReal.ofReal (h * Real.exp (-(h+d.discount)*u)) *
        (ENNReal.ofReal (q d r i (r.exposure i a u)) *
          A d r sign h i 0 (r.exposure i a u)) := by
  let s : State := ⟨i.val,0,a,0⟩
  let g := fun z => ENNReal.ofReal (sign * (afterArrival d r h s z).lastReceipt)
  have hs : StateObs (fun z : Mark => afterArrival d r h s z) :=
    markObs d hr (StateObs.const s) measurable_const measurable_id
  have hg : Measurable g := (measurable_const.mul hs.receipt).ennreal_ofReal
  unfold T
  rw [term_zero]
  refine (mark_split d hh g hg (fun u => r.price i (r.exposure i a u))
    (fun u => A d r sign h i 0 (r.exposure i a u)) (fun _ => 0) ?_).trans ?_
  · intro u hu y hy
    simp only [g, s, afterArrival, dif_pos i.isLt, Fin.eta,
      mul_div_cancel_left₀ _ hh.ne', zero_add, A]
    split
    · rw [mul_left_comm sign, ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp
  · simp only [mul_zero,add_zero,q]

theorem T_succ (hr : admissible d r) (sign h : ℝ) (hh : 0 < h)
    (i : Fin p.units) (n : ℕ) (a : ℝ) :
    T d r sign h i (n+1) a = ∫⁻ u in Ioi (0:ℝ),
      ENNReal.ofReal (h * Real.exp (-(h+d.discount)*u)) *
        (ENNReal.ofReal (q d r i (r.exposure i a u)) *
           A d r sign h i (n+1) (r.exposure i a u) +
         ENNReal.ofReal (1 - q d r i (r.exposure i a u)) *
           T d r sign h i n (r.exposure i a u)) := by
  let s : State := ⟨i.val,0,a,0⟩
  let g := fun z => term d r sign h (afterArrival d r h s z) n
  have hs : StateObs (fun z : Mark => afterArrival d r h s z) :=
    markObs d hr (StateObs.const s) measurable_const measurable_id
  have hg : Measurable g := measurable_term d hr sign hs measurable_const n
  unfold T
  rw [term_step d hr]
  refine mark_split d hh g hg (fun u => r.price i (r.exposure i a u))
    (fun u => A d r sign h i (n+1) (r.exposure i a u))
    (fun u => T d r sign h i n (r.exposure i a u)) ?_
  intro u hu y hy
  simp only [g, s, afterArrival, dif_pos i.isLt, Fin.eta,
    mul_div_cancel_left₀ _ hh.ne', zero_add, A, T]
  split <;> exact term_clock d hr sign h _ u _ _ n

end
end Live491
