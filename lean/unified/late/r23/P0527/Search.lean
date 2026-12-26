
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
set_option autoImplicit false
noncomputable section
namespace Search527
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- noise, history, causal. Indices are shifted by one. An observation stores
-- only released service marks and calls that have already arrived.
abbrev Point := ℝ × ℝ
structure Noise where
  arrival : ℕ → ℝ
  loc : ℕ → Point
  service : ℕ → ℝ
  seed : ℝ
inductive Action where
  | idle (z : Point)
  | route (i : ℕ)
  | start (i : ℕ)
  | work (i : ℕ)
structure Trace where
  q : ℝ → Point
  start : ℕ → ℝ
  finish : ℕ → ℝ
  travel : ℕ → ℝ
  order : ℕ → ℕ
  acts : ℝ → ℕ → Action
structure History where
  time : ℝ
  seed : ℝ
  calls : ℕ → Option (ℝ × Point)
  starts : ℕ → Option ℝ
  ends : ℕ → Option (ℝ × ℝ)
  disclosed : ℕ → Option ℝ
  track : ℝ → Option Point
  previous : ℝ → ℕ → Option Action

-- At coincident times serial numbers specify which actions already occurred.
def before (t : ℝ) (k : ℕ) (s : ℝ) (j : ℕ) := s < t ∨ (s = t ∧ j < k)
def started (a : Trace) (t : ℝ) (k i : ℕ) :=
  ∃ j, before t k (a.start i) j ∧ a.acts (a.start i) j = Action.start i
def history (w : Noise) (a : Trace) (t : ℝ) (k : ℕ)
    (reveal : ℕ → Prop) : History where
  time := t
  seed := w.seed
  calls i := if w.arrival i ≤ t then some (w.arrival i,w.loc i) else none
  starts i := if started a t k i then some (a.start i) else none
  ends i := if started a t k i ∧ a.finish i ≤ t then some (a.finish i,w.service i) else none
  disclosed i := if reveal i ∧ w.arrival i ≤ t then some (w.service i) else none
  track u := if u ∈ Icc 0 t then some (a.q u) else none
  previous s j := if before t k s j ∧ 0 ≤ s then some (a.acts s j) else none

-- induction, order, onsite, elapsed, travelLimit and limit evaluated
-- by the policy's trace map, on a single primitive probability space.
variable {Ω : Type} [MeasurableSpace Ω]
def realized (w : Noise) (a : Trace) :=
  Function.Bijective a.order ∧ ∀ i, w.arrival i ≤ a.start i ∧
  a.finish i = a.start i + w.service i ∧
  (∀ t ∈ Icc (a.start i) (a.finish i), a.q t = w.loc i) ∧
  a.finish (a.order i) ≤ a.start (a.order (i+1))
def timeValue (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace) (i : ℕ) :=
  ∫⁻ x, ENNReal.ofReal ((Φ x).finish i - (w x).arrival i) ∂P
def allowedLimit (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace) (v : ℝ≥0∞) :=
  (∃ d : ℝ≥0∞, d ≠ ⊤ ∧ Tendsto
    (fun i => ∫⁻ x, ENNReal.ofReal ((Φ x).travel i) ∂P) atTop (nhds d)) ∧
  Tendsto (timeValue P w Φ) atTop (nhds v)

theorem serviceTime (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace)
    (ha : ∀ᵐ x ∂P, realized (w x) (Φ x)) (i : ℕ) :
    timeValue P w Φ i =
      ∫⁻ x, ENNReal.ofReal ((Φ x).start i - (w x).arrival i + (w x).service i) ∂P := by
  apply lintegral_congr_ae
  filter_upwards [ha] with x hx
  rw [(hx.2 i).2.1]
  congr 1
  ring

-- Prefix stress test. On the event of no calls through time 1, stay on
-- the horizontal diameter of the square [-1,1]^2. idle feedback chooses
-- an endpoint according to current position, including the origin at t=0.
def target (x : ℝ) := if x < 0 then (-1:ℝ) else if x = 0 then 0 else 1
def feedback (p : Point) := Action.idle (target p.1,0)
def speed (x : ℝ) := if target x = x then 0 else (target x-x)/|target x-x|
def noCallPrefix (x : ℝ → ℝ) :=
  x 0 = 0 ∧ feedback (x 0,0) = Action.idle (0,0) ∧
  (∀ t ∈ Icc (0:ℝ) 1, x t ∈ Icc (-1:ℝ) 1 ∧ target (x t) ∈ Icc (-1:ℝ) 1) ∧
  ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt x (speed (x t)) t

theorem right : noCallPrefix (fun t => t) := by
  refine ⟨rfl,by simp [feedback,target],?_,?_⟩
  · rintro t ⟨h,u⟩
    have h0 : ¬ t < 0 := not_lt.mpr h
    simp only [target,if_neg h0]
    split <;> constructor <;> constructor <;> linarith
  · rintro t ⟨h,u⟩
    have h1 : speed t = 1 := by
      simp [speed,target,not_lt.mpr h.le,ne_of_gt h,ne_of_gt u,
        abs_of_pos (sub_pos.mpr u),div_self (ne_of_gt (sub_pos.mpr u))]
    rw [h1]
    exact hasDerivAt_id t

theorem left : noCallPrefix (fun t => -t) := by
  refine ⟨neg_zero,by simp [feedback,target],?_,?_⟩
  · rintro t ⟨h,u⟩
    dsimp only
    unfold target
    split
    · constructor <;> constructor <;> linarith
    · split <;> constructor <;> constructor <;> linarith
  · rintro t ⟨h,u⟩
    have h1 : speed (-t) = -1 := by
      have hn : -t < 0 := by linarith
      have hd : -1 - -t < 0 := by linarith
      have he : (-1:ℝ) ≠ -t := by linarith
      rw [speed,target,if_pos hn,if_neg he,abs_of_neg hd,div_neg,div_self (ne_of_lt hd)]
    rw [h1]
    exact (hasDerivAt_id t).neg

theorem ambiguity : ∃ x y : ℝ → ℝ, noCallPrefix x ∧ noCallPrefix y ∧ x (1/2) ≠ y (1/2) :=
  ⟨fun t => t,fun t => -t,right,left,by norm_num⟩
#print axioms serviceTime
#print axioms ambiguity
end Search527
end

noncomputable section
namespace Search527
open MeasureTheory Set Filter
open scoped ENNReal
attribute [local instance] Classical.propDecidable
def pending (w : Noise) (a : Trace) (t : ℝ) (k : ℕ) :=
  {i | w.arrival i ≤ t ∧ ¬started a t k i}
def candidates (h : History) := {i | h.calls i ≠ none ∧ h.starts i = none}
theorem fromObservations (w : Noise) (a : Trace) (t : ℝ) (k : ℕ) (r : ℕ → Prop) :
    candidates (history w a t k r) = pending w a t k := by
  ext i
  by_cases he : w.arrival i ≤ t <;> by_cases hs : started a t k i <;>
    simp [candidates,history,pending,he,hs]

def causal (π : History → Action) (w : Noise) (a : Trace) (r : ℝ → ℕ → ℕ → Prop) :=
  ∀ t k, a.acts t k = π (history w a t k (r t k))
theorem sameHistory (π : History → Action) (w w' : Noise) (a a' : Trace)
    (r r' : ℝ → ℕ → ℕ → Prop) (h : causal π w a r) (h' : causal π w' a' r')
    (t : ℝ) (k : ℕ) (e : history w a t k (r t k) = history w' a' t k (r' t k)) :
    a.acts t k = a'.acts t k ∧ pending w a t k = pending w' a' t k := by
  rw [h,h',←fromObservations w a t k (r t k),←fromObservations w' a' t k (r' t k),e]
  exact ⟨rfl,rfl⟩

theorem exclusive (w : Noise) (a : Trace) (h : realized w a)
    (hs : ∀ i, 0 ≤ w.service i) (t : ℝ) (i j : ℕ)
    (hi : t ∈ Ico (a.start i) (a.finish i)) (hj : t ∈ Ico (a.start j) (a.finish j)) :
    i = j := by
  have step (n : ℕ) : a.start (a.order n) ≤ a.finish (a.order n) := by
    rw [(h.2 _).2.1]; exact le_add_of_nonneg_right (hs _)
  have hm := monotone_nat_of_le_succ (f := fun n => a.start (a.order n))
    (fun n => (step n).trans (h.2 n).2.2.2)
  have ord (n m : ℕ) (hl : n < m) : a.finish (a.order n) ≤ a.start (a.order m) :=
    (h.2 n).2.2.2.trans (hm (show n+1 ≤ m from hl))
  obtain ⟨n,rfl⟩ := h.1.2 i
  obtain ⟨m,rfl⟩ := h.1.2 j
  rcases lt_trichotomy n m with hn|he|hm
  · exact False.elim (hi.2.not_le ((ord n m hn).trans hj.1))
  · rw [he]
  · exact False.elim (hj.2.not_le ((ord m n hm).trans hi.1))

variable {Ω : Type} [MeasurableSpace Ω]
theorem limitRewrite (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace)
    (ha : ∀ᵐ x ∂P, realized (w x) (Φ x)) (v : ℝ≥0∞) :
    allowedLimit P w Φ v ↔
    (∃ d : ℝ≥0∞, d ≠ ⊤ ∧ Tendsto
    (fun i => ∫⁻ x, ENNReal.ofReal ((Φ x).travel i) ∂P) atTop (nhds d)) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((Φ x).start i - (w x).arrival i +
      (w x).service i) ∂P) atTop (nhds v) := by
  unfold allowedLimit
  have e : timeValue P w Φ = (fun i => ∫⁻ x, ENNReal.ofReal ((Φ x).start i - (w x).arrival i +
      (w x).service i) ∂P) := funext (serviceTime P w Φ ha)
  rw [e]
#print axioms fromObservations
#print axioms sameHistory
#print axioms exclusive
#print axioms limitRewrite
end Search527
end