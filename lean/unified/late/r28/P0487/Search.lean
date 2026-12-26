import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
namespace Audit487
open MeasureTheory Set
open scoped ENNReal

/- Period t is indexed from 0 here. The reference's information is the
   comap by the projection to the strict past (reference.tex 17–24).
   The manuscript instead specifies Borel functions on that whole past.
   An everywhere-defined right inverse is used only for the proof. -/
abbrev Tape (T : ℕ) := Fin T → ℝ
abbrev Prices (T : ℕ) := Fin T → Tape T → ℝ
variable {T : ℕ}
def past (t : Fin T) (w : Tape T) : Tape t.val :=
  fun i => w ⟨i.val, lt_trans i.isLt t.isLt⟩
def pad (t : Fin T) (u : Tape t.val) : Tape T :=
  fun i => if h : i.val < t.val then u ⟨i.val,h⟩ else 0
theorem sectionPast (t : Fin T) (u : Tape t.val) : past t (pad t u) = u := by
  funext i
  simp [past,pad,i.isLt]
def refRules (P : Set ℝ) (p : Prices T) : Prop :=
  ∀ t, (∀ w, p t w ∈ P) ∧ Measurable[MeasurableSpace.comap (past t) inferInstance] (p t)
def subRules (P : Set ℝ) (p : Prices T) : Prop :=
  ∃ g : (t : Fin T) → Tape t.val → ℝ,
    ∀ t, Measurable (g t) ∧ (∀ u, g t u ∈ P) ∧ ∀ w, p t w = g t (past t w)

theorem allRules (P : Set ℝ) (p : Prices T) : refRules P p ↔ subRules P p := by
  constructor
  · intro h
    refine ⟨fun t => p t ∘ pad t, fun t => ⟨?_,fun u => (h t).1 _,?_⟩⟩
    · have hs : @Measurable _ _ _ (MeasurableSpace.comap (past t) inferInstance) (pad t) := by
        intro A hA
        obtain ⟨B,hB,rfl⟩ := hA
        rw [Set.preimage_preimage]
        have hc : past t ∘ pad t = id := funext (sectionPast t)
        change MeasurableSet ((past t ∘ pad t) ⁻¹' B)
        rw [hc]
        exact hB
      exact (h t).2.comp hs
    · intro w
      obtain ⟨B,hB,hEq⟩ := (h t).2 (measurableSet_singleton (p t w))
      have mem : w ∈ past t ⁻¹' B := by rw [hEq]; exact rfl
      have same : pad t (past t w) ∈ past t ⁻¹' B := by
        rw [Set.mem_preimage, sectionPast]; exact mem
      rw [hEq] at same
      exact (show p t (pad t (past t w)) = p t w from same).symm
  · rintro ⟨g,h⟩ t
    have hp : p t = g t ∘ past t := funext (h t).2.2
    rw [hp]
    refine ⟨fun w => (h t).2.1 _,?_⟩
    have ht : Measurable[MeasurableSpace.comap (past t) inferInstance] (past t) :=
      Measurable.of_comap_le le_rfl
    exact (h t).1.comp ht

/- Each tick contains (posted price, realized willingness). Reference (2)
   branches on a sale for every selling period, including T. Boundary (3)
   applies for y=0 or no remaining period. We evaluate the branches of
   the actual chosen policy, without replacing that policy by a maximizer. -/
abbrev Tick := ℝ × ℝ
def terminal (b : ℝ) := max (-b) 0
def branch : List Tick → ℝ → ℕ → ℝ
  | [], b, _ => terminal b
  | _ :: _, b, 0 => terminal b
  | (p,w) :: tail, b, y+1 =>
      if p ≤ w then branch tail (b-p) y else branch tail b (y+1)

-- Manuscript inventory decrement, receipt and signed debt, including T.
def next (y : ℕ) (e : Tick) := y - (if e.1 ≤ e.2 then 1 else 0)
def units (y : ℕ) (e : Tick) : ℕ := if 0 < y ∧ e.1 ≤ e.2 then 1 else 0
def income : List Tick → ℕ → ℝ
  | [], _ => 0
  | e :: tail, y => e.1 * ((y:ℝ) - (next y e:ℝ)) + income tail (next y e)
def debt : List Tick → ℝ → ℕ → ℝ
  | [], b, _ => b
  | e :: tail, b, y => debt tail (b-e.1*(units y e:ℝ)) (next y e)
theorem actual (y : ℕ) (e : Tick) :
    (y:ℝ) - (next y e:ℝ) = (units y e:ℝ) := by
  cases y <;> by_cases h : e.1 ≤ e.2 <;> simp [next,units,h]
theorem account (s : List Tick) (b : ℝ) (y : ℕ) : debt s b y = b - income s y := by
  induction s generalizing b y with
  | nil => simp [income,debt]
  | cons e tail ih =>
    rw [income,debt,ih,actual]
    ring
theorem emptyStock (s : List Tick) (b : ℝ) : debt s b 0 = b := by
  induction s with
  | nil => rfl
  | cons e tail ih => simpa [debt,units,next] using ih
theorem everyPath (s : List Tick) (b : ℝ) (y : ℕ) :
    branch s b y = max (income s y - b) 0 := by
  have path (u : List Tick) (d : ℝ) (n : ℕ) :
      branch u d n = terminal (debt u d n) := by
    induction u generalizing d n with
    | nil => rfl
    | cons e tail ih =>
      rcases e with ⟨p,w⟩
      cases n with
      | zero => rw [emptyStock]; rfl
      | succ j => by_cases h : p ≤ w <;> simp [branch,debt,next,units,h,ih]
  rw [path,account,terminal,neg_sub]

/- Directly integrate the reference T-period branches. No continuity,
   finite support, absence of atoms, or sign assumption on prices.
   The branch equality also checks the exact current-price Bellman score
   for any two nonnegative extended continuation values. -/
def mix (μ : Measure ℝ) (p : ℝ) (win lose : ℝ≥0∞) :=
  μ (Ici p) * win + (1-μ (Ici p))*lose
theorem backup (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (win lose : ℝ≥0∞) :
    (∫⁻ w : ℝ, (if p ≤ w then win else lose) ∂μ) = mix μ p win lose := by
  have h (w : ℝ) : (if p ≤ w then win else lose) =
      (Ici p).indicator (fun _ => win) w + (Ici p)ᶜ.indicator (fun _ => lose) w := by
    by_cases h : p ≤ w
    · simp [Set.indicator,h,not_lt_of_ge h]
    · simp [Set.indicator,h,lt_of_not_ge h]
  simp_rw [h]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ici),
      lintegral_indicator_const measurableSet_Ici,lintegral_indicator_const measurableSet_Ici.compl,
      prob_compl_eq_one_sub measurableSet_Ici, mix, mul_comm win, mul_comm lose]
theorem finalPeriod (μ : Measure ℝ) [IsProbabilityMeasure μ] (b p : ℝ) (y : ℕ) :
    (∫⁻ w : ℝ, ENNReal.ofReal (max (income [(p,w)] (y+1) - b) 0) ∂μ) =
     mix μ p (ENNReal.ofReal (terminal (b-p))) (ENNReal.ofReal (terminal b)) := by
  rw [← backup]
  apply lintegral_congr
  intro w
  rw [← everyPath,branch]
  split <;> rfl

def history (p : Prices T) (w : Tape T) : List Tick :=
  List.ofFn (fun t => (p t w,w t))
def refEquity (ν : Measure (Tape T)) (b : ℝ) (y : ℕ) (p : Prices T) :=
  ∫⁻ w, ENNReal.ofReal (branch (history p w) b y) ∂ν
def subEquity (ν : Measure (Tape T)) (b : ℝ) (y : ℕ) (p : Prices T) :=
  ∫⁻ w, ENNReal.ofReal (max (income (history p w) y - b) 0) ∂ν

theorem reward (ν : Measure (Tape T)) (b : ℝ) (y : ℕ) :
    refEquity ν b y = subEquity ν b y := by
  funext p
  exact lintegral_congr (fun w => congrArg ENNReal.ofReal (everyPath (history p w) b y))
def best (valid : Prices T → Prop) (J : Prices T → ℝ≥0∞) (p : Prices T) : Prop :=
  valid p ∧ ∀ q, valid q → J q ≤ J p
theorem optimum (ν : Measure (Tape T)) (P : Set ℝ) (b : ℝ) (y : ℕ) :
    (∀ p z, (refRules P p ∧ refEquity ν b y p = z) ↔
        (subRules P p ∧ subEquity ν b y p = z)) ∧
    best (refRules P) (refEquity ν b y) = best (subRules P) (subEquity ν b y) := by
  have v : @refRules T P = @subRules T P := funext fun p => propext (allRules P p)
  rw [v,reward]
  exact ⟨fun _ _ => Iff.rfl,rfl⟩

-- A one-period diagnostic. If one ignores (2) and the sale rule, the
-- truncated inventory recursion (48–60) alone has no Y₂ constraint.
theorem omission : ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
    max (2*((1:ℝ)-a)-1) 0 ≠ max (2*((1:ℝ)-b)-1) 0 := by
  exact ⟨0,1,by decide,by decide,by norm_num⟩

end Audit487
end
#print axioms Audit487.allRules
#print axioms Audit487.actual
#print axioms Audit487.account
#print axioms Audit487.everyPath
#print axioms Audit487.backup
#print axioms Audit487.finalPeriod
#print axioms Audit487.reward
#print axioms Audit487.optimum
#print axioms Audit487.omission
