import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner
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
-- import Mathlib.MeasureTheory.Integral.Bochner
namespace Water
open WholeReference MeasureTheory Set
open scoped ENNReal BigOperators
abbrev S := ℝ × Nat
abbrev A := Bool × ℝ
def water (s : S) (a : A) : ℝ := if a.1 then 0 else s.1
def age (s : S) (a : A) : Nat := if a.1 then 0 else s.2
def change (s : S) (a : A) (z : ℝ) : S :=
  (max (water s a + a.2 - z) 0,age s a + 1)
def allows (d : Data) (s : S) (a : A) :=
  0 ≤ a.2 ∧ a.2 ≤ d.capacity-water s a ∧ (s.2 < d.gapLimit ∨ a.1 = true)
def guard (d : Data) (s : S) (a : A) : A := if allows d s a then a else (true,0)
def good (d : Data) (s : S) := 0 ≤ s.1 ∧ s.2 ≤ d.gapLimit
def cut (d : Data) (x : Policy) : Nat → Path → S
  | 0,_ => (d.initialWater,d.initialAge)
  | n+1,w => change (cut d x n w) (guard d (cut d x n w) (act x w n)) (w n)
def pad {n : Nat} (z : Fin n → ℝ) (i : Nat) := if h : i<n then z ⟨i,h⟩ else 0
def normalized (d : Data) (x : Policy) : Policy :=
  ⟨fun n z => guard d (cut d x n (pad z)) (x.action n z)⟩

variable {d : Data} {x : Policy}
theorem stockStep (d : Data) (x : Policy) (w : Path) (n : Nat) :
    stock d x w (n+1) = change (stock d x w n) (act x w n) (w n) := by rw [stock]; rfl
theorem causal (d : Data) (x : Policy) (n : Nat) (w z : Path) (h : ∀ j<n, w j = z j) :
    cut d x n w = cut d x n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : act x w n = act x z n := congrArg (x.action n)
      (funext (fun j => h _ (lt_trans j.isLt (Nat.lt_succ_self n))))
    rw [cut,cut,ih (fun j hj => h _ (lt_trans hj (Nat.lt_succ_self n))),e,h _ (Nat.lt_succ_self n)]
theorem corrected (d : Data) (x : Policy) (w : Path) (n : Nat) :
    act (normalized d x) w n = guard d (cut d x n w) (act x w n) := by
  change guard d (cut d x n (pad (fun j : Fin n => w j.val))) (act x w n) = _
  rw [causal d x n _ w (fun j hj => by simp [pad,hj])]
theorem correctedStock (d : Data) (x : Policy) (w : Path) (n : Nat) :
    stock d (normalized d x) w n = cut d x n w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stockStep,cut,ih,corrected]
theorem validStep (h : valid d) (s : S) (a : A) (z : ℝ) :
    allows d s (guard d s a) ∧ good d (change s (guard d s a) z) := by
  have lt := h.2.2.2.2.1
  have cap := h.2.2.2.2.2.2.2.1
  have safe : allows d s (guard d s a) := by
    unfold guard
    split
    · assumption
    · simpa [allows,water] using cap
  refine ⟨safe,le_max_right _ _,?_⟩
  change age _ _ + 1 ≤ _
  rcases safe.2.2 with early | reset
  · unfold age
    split <;> omega
  · simp [age,reset]; exact lt
theorem pathwise (h : valid d) (x : Policy) (w : Path) (n : Nat) :
    good d (stock d (normalized d x) w n) ∧
      allows d (stock d (normalized d x) w n) (act (normalized d x) w n) := by
  rw [correctedStock,corrected]
  refine ⟨?_,(validStep h _ _ 0).1⟩
  cases n with
  | zero => exact ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.1⟩
  | succ n => rw [cut]; exact (validStep h _ _ _).2

section Measurability
variable {B : Type} [MeasurableSpace B] {f : B → S} {g : B → A}
theorem waterM (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => water (f z) (g z)) :=
  Measurable.ite (hg.fst (measurableSet_singleton true)) measurable_const hf.fst
theorem guardM (d : Data) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => guard d (f z) (g z)) := by
  have can : MeasurableSet {z | allows d (f z) (g z)} :=
    (measurableSet_le measurable_const hg.snd).inter
      ((measurableSet_le hg.snd (measurable_const.sub (waterM hf hg))).inter
        ((measurableSet_lt hf.snd measurable_const).union (hg.fst (measurableSet_singleton true))))
  exact Measurable.ite can hg measurable_const
theorem changeM {e : B → ℝ} (hf : Measurable f) (hg : Measurable g) (he : Measurable e) :
    Measurable (fun z => change (f z) (g z) (e z)) := by
  have a : Measurable (fun z => age (f z) (g z)) :=
    Measurable.ite (hg.fst (measurableSet_singleton true)) measurable_const hf.snd
  exact ((((waterM hf hg).add hg.snd).sub he).max measurable_const).prod_mk
    ((measurable_of_countable (fun n : Nat => n+1)).comp a)
theorem cutM (d : Data) (hx : ∀ n, Measurable (x.action n)) (n : Nat) :
    Measurable (cut d x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ma : Measurable (fun w => act x w n) :=
      (hx n).comp (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val))
    exact changeM ih (guardM d ih ma) (measurable_pi_apply n)
theorem normalM (d : Data) (hx : ∀ n, Measurable (x.action n)) (n : Nat) :
    Measurable ((normalized d x).action n) := by
  have padM : Measurable (@pad n) := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j<n
    · simp only [pad,dif_pos h]
      exact measurable_pi_apply _
    · simp only [pad,dif_neg h]
      exact measurable_const
  exact guardM d ((cutM d hx n).comp padM) (hx n)
end Measurability

def localLaw (d : Data) (x : Policy) (w : Path) (n : Nat) :=
  good d (stock d x w n) ∧ 0 ≤ (act x w n).2 ∧
    (act x w n).2 ≤ d.capacity-water (stock d x w n) (act x w n)
theorem noChange (w : Path) (law : ∀ n, localLaw d x w n) (n : Nat) :
    stock d (normalized d x) w n = stock d x w n ∧
    act (normalized d x) w n = act x w n := by
  have lift : ∀ k, stock d (normalized d x) w k = stock d x w k →
      act (normalized d x) w k = act x w k := by
    intro k hs
    have next := (law (k+1)).1.2
    rw [stockStep] at next
    change age (stock d x w k) (act x w k) + 1 ≤ d.gapLimit at next
    rw [corrected,← correctedStock,hs,guard,if_pos]
    refine ⟨(law k).2.1,(law k).2.2,?_⟩
    by_cases h : (act x w k).1 = true
    · exact Or.inr h
    · simp only [age,if_neg h] at next
      exact Or.inl next
  induction n with
  | zero => exact ⟨rfl,lift _ rfl⟩
  | succ n ih =>
    have e : stock d (normalized d x) w (n+1) = stock d x w (n+1) := by
      rw [stockStep,stockStep,ih.1,ih.2]
    exact ⟨e,lift _ e⟩

def expense (d : Data) (x : Policy) (w : Path) (n : Nat) :=
  let s := stock d x w n
  let a := act x w n
  let available := water s a + a.2
  d.purchaseCost*a.2 + d.lostCost*max (w n-available) 0 +
    d.health (age s a : ℝ)*min available (w n) + (if a.1 then d.flushCost*s.1 else 0)
theorem expenseEq (d : Data) (x : Policy) (w : Path) (n : Nat) :
    expense d x w n = stage d x w n := by
  have L : ∀ a b : ℝ, max (b-a) 0 = - min (a-b) 0 := by
    intro a b
    rcases le_total a b with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_left (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right (sub_nonneg.mpr h),neg_zero]
  have C : ∀ a b : ℝ, min a b = a - max (a-b) 0 := by
    intro a b
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
  unfold expense stage
  dsimp only [water,age]
  rw [L,C _ (w n),mul_neg,sub_eq_add_neg (d.purchaseCost * _)]

def originalCost (d : Data) (x : Policy) :=
  ∫⁻ w, ∑' n : Nat, ENNReal.ofReal (d.discount ^ n * expense d x w n) ∂d.paths
def original (d : Data) (x : Policy) :=
  (∀ n, Measurable (x.action n)) ∧ ∀ w : Path, (∀ j, 0 ≤ w j) → ∀ n,
    good d (stock d x w n) ∧ allows d (stock d x w n) (act x w n)
theorem observed (d : Data) (x : Policy) (hx : (gold ()).feasible d x) :
    ∀ᵐ w ∂d.paths, ∀ n, localLaw d x w n := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [hx.2 n] with w hw
  exact ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩
theorem toOriginal (h : valid d) (hx : (gold ()).feasible d x) :
    original d (normalized d x) ∧
    (∀ᵐ w ∂d.paths, ∀ n, stock d (normalized d x) w n = stock d x w n ∧
      act (normalized d x) w n = act x w n) ∧
    originalCost d (normalized d x) = (gold ()).value d x := by
  refine ⟨⟨normalM d hx.1,fun w _ n => pathwise h x w n⟩,?_,?_⟩
  · filter_upwards [observed d x hx] with w hw
    exact noChange w hw
  · apply lintegral_congr_ae
    filter_upwards [observed d x hx] with w hw
    apply tsum_congr
    intro n
    rw [expenseEq]
    unfold stage
    rw [(noChange w hw n).1,(noChange w hw n).2]
theorem positive (h : valid d) : ∀ᵐ w ∂d.paths, ∀ n, 0 ≤ w n := by
  apply ae_all_iff.mpr
  intro n
  rw [ae_iff]
  have hz := h.2.2.2.1 {n} (fun _ => Iio 0) (fun _ _ => measurableSet_Iio)
  simpa [h.2.2.1] using hz
theorem toGold (h : valid d) (hx : original d x) :
    (gold ()).feasible d x ∧ (gold ()).value d x = originalCost d x := by
  refine ⟨⟨hx.1,?_⟩,?_⟩
  · intro n
    filter_upwards [positive h] with w hw
    obtain ⟨a,b⟩ := hx.2 w hw n
    exact ⟨a.1,a.2,b.1,b.2.1⟩
  · simp only [originalCost,expenseEq]
    rfl
/-- All intermediate and closing stock bounds follow on any nonnegative
    demand path. The deadline is mandatory even for an empty tank. -/
theorem bounds (d : Data) (s : S) (a : A) (z : ℝ) (hz : 0 ≤ z)
    (hs : good d s) (ha : allows d s a) :
    (s.2 = d.gapLimit → a.1 = true) ∧ 0 ≤ water s a + a.2 ∧
    water s a + a.2 ≤ d.capacity ∧ (change s a z).1 ≤ d.capacity := by
  have w : 0 ≤ water s a := by unfold water; split; exact le_rfl; exact hs.1
  have openStock := add_nonneg w ha.1
  have cap : water s a + a.2 ≤ d.capacity := by linarith [ha.2.1]
  refine ⟨fun h => ha.2.2.resolve_left (not_lt.mpr h.ge),openStock,cap,?_⟩
  exact max_le (le_trans (sub_le_self _ hz) cap) (openStock.trans cap)

/-- The raw historical controller first flushes, then orders. Its
    demand projection yields a Borel full-history implementation of
    every normalized policy, including all off-path choices. -/
abbrev Hist (n : Nat) := (Fin n → S × A × ℝ) × S
def demands {n : Nat} (h : Hist n) := fun j => (h.1 j).2.2
def report (d : Data) (x : Policy) (w : Path) (n : Nat) : Hist n :=
  (fun j => (stock d x w j.val,act x w j.val,w j.val),stock d x w n)
def flush (x : Policy) (n : Nat) (h : Hist n) := (x.action n (demands h)).1
def order (x : Policy) (n : Nat) (h : Hist n) (_r : Bool) := (x.action n (demands h)).2
theorem recover (hx : ∀ n, Measurable (x.action n)) (n : Nat) :
    Measurable (flush x n) ∧ (∀ r, Measurable (fun h => order x n h r)) ∧
    ∀ d w, let h := report d x w n
           (flush x n h, order x n h (flush x n h)) = act x w n := by
  have dm : Measurable (@demands n) :=
    measurable_pi_lambda _ (fun j => ((measurable_pi_apply j).comp measurable_fst).snd.snd)
  exact ⟨((hx n).comp dm).fst,fun _ => ((hx n).comp dm).snd,fun _ _ => rfl⟩

end Water
open Water WholeReference MeasureTheory
theorem effective (d : Data) (h : (gold ()).accepts d) :
    (∀ x, (gold ()).feasible d x → ∃ y, original d y ∧
      (∀ᵐ w ∂d.paths, ∀ n, act y w n = act x w n) ∧ originalCost d y = (gold ()).value d x) ∧
    (∀ y, original d y → (gold ()).feasible d y ∧ (gold ()).value d y = originalCost d y) := by
  refine ⟨?_,fun _ hy => toGold h hy⟩
  intro x hx
  obtain ⟨a,b,c⟩ := toOriginal h hx
  refine ⟨normalized d x,a,?_,c⟩
  filter_upwards [b] with w hw
  exact fun n => (hw n).2
end
#print axioms Water.causal
#print axioms Water.normalM
#print axioms Water.pathwise
#print axioms Water.noChange
#print axioms Water.expenseEq
#print axioms Water.bounds
#print axioms Water.recover
#print axioms effective

#check Water.causal
#check Water.normalM
#check Water.pathwise
#check Water.noChange
#check Water.expenseEq
#check Water.bounds
#check Water.recover
#check effective
