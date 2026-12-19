import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.EReal
import Mathlib.Tactic
noncomputable section
namespace AmericanPrimal
open MeasureTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
abbrev Policy (Ω : Type) (n : ℕ) := Ω → Fin n → Bool
def observedActions (a : Policy Ω n) (t : Fin n) (w : Ω) := fun i : {i : Fin n // i ≤ t} => a w i
def choices (F : Fin n → MeasurableSpace Ω) (a : Policy Ω n) : Prop :=
  (∀ w, (∑ i, if a w i then (1:ℕ) else 0) ≤ 1) ∧
  ∀ t, ∀ S : Set ({i : Fin n // i ≤ t} → Bool), @MeasurableSet Ω (F t) {w | observedActions a t w ∈ S}
def period (rate : Ω → Fin n → ℝ) (δ : ℝ) (w : Ω) (t : Fin n) :=
  Real.exp (-δ * (∑ i : Fin n, if i < t then rate w i else 0))
def refPay (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (w : Ω) :=
  ∑ t, if a w t then period rate δ w t * (K-stock w t) else 0
def submittedPay (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (w : Ω) :=
  ∑ t, -(period rate δ w t) * (stock w t-K) * (if a w t then 1 else 0)
def upper (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (w : Ω) :=
  ∑ t, period rate δ w t * max (K-stock w t) 0
theorem pays (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) :
    submittedPay rate stock δ K a = refPay rate stock δ K a := by
  funext w
  apply Finset.sum_congr rfl
  intro t _
  cases he : a w t <;> simp [he] <;> ring
theorem bounded (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (w : Ω) :
    refPay rate stock δ K a w ≤ upper rate stock δ K w := by
  apply Finset.sum_le_sum
  intro t _
  have hp : 0 ≤ period rate δ w t := (Real.exp_pos _).le
  cases he : a w t
  · exact mul_nonneg hp (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hp

def expected (P : Measure Ω) (X : Ω → ℝ) : Option EReal :=
  let pos := ∫⁻ w, ENNReal.ofReal (X w) ∂P
  let neg := ∫⁻ w, ENNReal.ofReal (-(X w)) ∂P
  if pos = ⊤ ∧ neg = ⊤ then none else some ((pos : EReal) - (neg : EReal))
theorem decline (F : Fin n → MeasurableSpace Ω) (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) :
    choices F (fun _ _ => false) ∧ refPay rate stock δ K (fun _ _ => false) = (fun _ => 0) := by
  constructor
  · constructor
    · intro w; simp
    · intro t S
      change @MeasurableSet Ω (F t) ((fun _ : Ω => (fun _ : {i : Fin n // i ≤ t} => false)) ⁻¹' S)
      by_cases h : (fun _ : {i : Fin n // i ≤ t} => false) ∈ S
      · simp [h]
      · simp [h]
  · funext w; simp [refPay]
theorem whole (m : MeasurableSpace Ω) (P : @Measure Ω m) (F : Fin n → MeasurableSpace Ω) (rate stock : Ω → Fin n → ℝ)
    (δ K : ℝ) (a : Policy Ω n) (z : Option EReal) :
    (choices F a ∧ @expected Ω m P (refPay rate stock δ K a) = z) ↔
    (choices F a ∧ (∀ w, submittedPay rate stock δ K a w ≤ upper rate stock δ K w) ∧
      @expected Ω m P (submittedPay rate stock δ K a) = z) := by
  rw [pays]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,bounded rate stock δ K a,e⟩
  · rintro ⟨h,_,e⟩
    exact ⟨h,e⟩
#print axioms whole
#print axioms decline
end AmericanPrimal
end


noncomputable section
namespace AmericanAudit
open MeasureTheory Set
open scoped ENNReal
theorem extension (spent stop : Bool) : ((!spent || !stop) = true) ↔ (spent = true → stop = false) := by
  cases spent <;> cases stop <;> decide
-- If spent, the only continuation is zero; if unspent, stopping earns signed payoff g
-- while declining earns c. The terminal case is c=0. Extended nonnegative c is permitted.
def actions (spent : Bool) : Set Bool := {stop | spent = true → stop = false}
def actionValue (g c : EReal) (stop : Bool) := if stop then g else c
theorem unspent (g c : EReal) :
    IsGreatest (actionValue g c '' actions false) (max g c) := by
  constructor
  · rcases le_total g c with h|h
    · exact ⟨false,by simp [actions],by simp [actionValue,max_eq_right h]⟩
    · exact ⟨true,by simp [actions],by simp [actionValue,max_eq_left h]⟩
  · rintro _ ⟨t,_,rfl⟩
    cases t <;> simp [actionValue]
theorem spent (g : EReal) :
    IsGreatest (actionValue g 0 '' actions true) 0 := by
  constructor
  · exact ⟨false,by simp [actions],rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    have he : t = false := ht rfl
    simp [he,actionValue]
theorem nonnegative (g c : EReal) (h : 0 ≤ c) : 0 ≤ max g c :=
  h.trans (le_max_right _ _)
theorem expectedDomain {Ω : Type} [MeasurableSpace Ω] (p : Measure Ω) (y : Ω → ℝ) :
    (AmericanPrimal.expected p y).isSome = true ↔
      ((∫⁻ w, ENNReal.ofReal (y w) ∂p) < ⊤ ∨ (∫⁻ w, ENNReal.ofReal (-(y w)) ∂p) < ⊤) := by
  classical
  unfold AmericanPrimal.expected
  dsimp only
  split_ifs with h
  · simp_all
  · simp only [Option.isSome_some, true_iff]
    by_contra hn
    push_neg at hn
    exact h ⟨top_unique hn.1,top_unique hn.2⟩
#print axioms extension
#print axioms unspent
#print axioms spent
#print axioms nonnegative
#print axioms expectedDomain
end AmericanAudit
end

namespace ClaudePut
open AmericanPrimal MeasureTheory Set
variable {Ω : Type} {n : ℕ} {H : Fin n → Type} (obs : (t : Fin n) → Ω → H t)
  (events : (t : Fin n) → MeasurableSpace (H t))

def filtration (t : Fin n) : MeasurableSpace Ω := (events t).comap (obs t)

/-- Evaluating any measurable discrete action prefix at two identical histories
gives the same answer, including on histories of probability zero. -/
theorem samePrefix (a : Policy Ω n) (ha : choices (filtration obs events) a)
    (t : Fin n) {u v : Ω} (h : obs t u = obs t v) :
    observedActions a t u = observedActions a t v := by
  let S := ({observedActions a t u} : Set ({i : Fin n // i ≤ t} → Bool))
  obtain ⟨s, _, hs⟩ := ha.2 t S
  have hu : u ∈ {w | observedActions a t w ∈ S} := rfl
  rw [← hs] at hu
  have hv : v ∈ obs t ⁻¹' s := by
    change obs t v ∈ s
    rw [← h]
    exact hu
  rw [hs] at hv
  exact (show observedActions a t v = observedActions a t u from hv).symm

/-- con_feas, con_nonant, con_pointwise, def_U, def_J and the primal objective.
The score includes both infinite expectations and the undefined two-sided case. -/
theorem businessGraph (m : MeasurableSpace Ω) (P : @Measure Ω m)
    (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (z : Option EReal) :
    (choices (filtration obs events) a ∧ @expected Ω m P (refPay rate stock δ K a) = z) ↔
    (choices (filtration obs events) a ∧
      (∀ t u v, obs t u = obs t v → observedActions a t u = observedActions a t v) ∧
      (∀ w, submittedPay rate stock δ K a w ≤ upper rate stock δ K w) ∧
      @expected Ω m P (submittedPay rate stock δ K a) = z) := by
  constructor
  · intro hr
    obtain ⟨hc,hb,hz⟩ := (whole m P _ rate stock δ K a z).mp hr
    exact ⟨hc,fun t _ _ h => samePrefix obs events a hc t h,hb,hz⟩
  · rintro ⟨hc,_,hb,hz⟩
    exact (whole m P _ rate stock δ K a z).mpr ⟨hc,hb,hz⟩
#print axioms samePrefix
#print axioms businessGraph
end ClaudePut
