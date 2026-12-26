
import Mathlib.Data.Real.Sqrt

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
noncomputable section
namespace Search527
open Set MeasureTheory Filter
open scoped ENNReal
attribute [local instance] Classical.propDecidable

-- Indices in service order must be read through a permutation, not through
-- the arrival labels. At equal times use the start action's serial number.
def waitingByOrder (w : Noise) (a : Trace) (t : ℝ) (k : ℕ) :=
  {i | w.arrival i ≤ t} \ (a.order '' {j | started a t k (a.order j)})
theorem orderQueue (w : Noise) (a : Trace) (ha : realized w a) (t : ℝ) (k : ℕ) :
    waitingByOrder w a t k = pending w a t k := by
  ext i
  obtain ⟨n,rfl⟩ := ha.1.2 i
  simp [waitingByOrder,pending,Set.mem_image,ha.1.1.eq_iff]

def dist2 (x y : Point) := Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2)
def speed2 (a : Trace) (t : ℝ) :=
  Real.sqrt ((deriv (fun r => (a.q r).1) t)^2 + (deriv (fun r => (a.q r).2) t)^2)
def roadTime (a : Trace) (k : ℕ) :=
  ∫ t in Icc (a.finish (a.order k)) (a.start (a.order (k+1))), speed2 a t

def drives (w : Noise) (a : Trace) :=
  a.travel (a.order 0) = 0 ∧ ∀ k,
    a.travel (a.order (k+1)) = roadTime a k ∧
    dist2 (w.loc (a.order (k+1))) (w.loc (a.order k)) ≤ a.travel (a.order (k+1)) ∧
    a.finish (a.order k) + a.travel (a.order (k+1)) ≤ a.start (a.order (k+1))
def previous (a : Trace) (i : ℕ) := Function.invFun a.order i
def travel (a : Trace) (i : ℕ) :=
  match previous a i with
  | 0 => 0
  | k+1 => roadTime a k
def referenceDrive (w : Noise) (a : Trace) :=
  ∀ i, a.travel i = travel a i ∧
    ∀ k, previous a i = k+1 →
       dist2 (w.loc i) (w.loc (a.order k)) ≤ travel a i ∧
       a.finish (a.order k) + travel a i ≤ a.start i

theorem allPredecessors (w : Noise) (a : Trace) (ha : realized w a) :
    drives w a ↔ referenceDrive w a := by
  have he (k : ℕ) : previous a (a.order k) = k := Function.leftInverse_invFun ha.1.1 k
  constructor
  · rintro ⟨h0,h⟩ i
    obtain ⟨n,rfl⟩ := ha.1.2 i
    cases n with
    | zero => simp [travel,he,h0]
    | succ n =>
      obtain ⟨e,g,j⟩ := h n
      rw [e] at g j
      simp [travel,he,e,g,j]
  · intro h
    refine ⟨by simpa [travel,he] using (h (a.order 0)).1,fun k => ?_⟩
    obtain ⟨e,hk⟩ := h (a.order (k+1))
    rw [e]
    exact ⟨by simp [travel,he],hk k (he _)⟩

def direction (p y : Point) :=
  if y = p then ((0:ℝ),(0:ℝ)) else ((y.1-p.1)/dist2 y p,(y.2-p.2)/dist2 y p)
def aiming (a : Trace) (t : ℝ) (y : Point) :=
  HasDerivAt (fun r => (a.q r).1) (direction (a.q t) y).1 t ∧
  HasDerivAt (fun r => (a.q r).2) (direction (a.q t) y).2 t
theorem unitMotion (a : Trace) (t : ℝ) (y : Point) (h : aiming a t y) :
    speed2 a t = if y = a.q t then 0 else 1 := by
  unfold speed2
  rw [h.1.deriv,h.2.deriv]
  by_cases e : y = a.q t
  · simp [direction,e]
  · have hp : 0 < (y.1-(a.q t).1)^2 + (y.2-(a.q t).2)^2 := by
      by_contra! hn
      apply e
      exact Prod.ext (by nlinarith [sq_nonneg (y.2-(a.q t).2)])
        (by nlinarith [sq_nonneg (y.1-(a.q t).1)])
    simp only [direction,if_neg e,div_pow,←add_div,dist2,Real.sq_sqrt hp.le,div_self hp.ne',
      Real.sqrt_one]

-- Universal quantification over the common induced law allows additional
-- path conditions to be tested jointly without choosing new random sources.
variable {Ω : Type} [MeasurableSpace Ω]
def constrained (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace) (v : ℝ≥0∞) :=
  (∀ᵐ x ∂P, realized (w x) (Φ x) ∧ drives (w x) (Φ x)) ∧ allowedLimit P w Φ v
def physical (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace) (v : ℝ≥0∞) :=
  (∀ᵐ x ∂P, realized (w x) (Φ x) ∧ referenceDrive (w x) (Φ x)) ∧
  (∃ d : ℝ≥0∞, d ≠ ⊤ ∧ Tendsto
    (fun i => ∫⁻ x, ENNReal.ofReal (travel (Φ x) i) ∂P) atTop (nhds d)) ∧
  Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((Φ x).start i - (w x).arrival i +
      (w x).service i) ∂P) atTop (nhds v)

theorem process (P : Measure Ω) (w : Ω → Noise) (Φ : Ω → Trace) (v : ℝ≥0∞) :
    constrained P w Φ v ↔ physical P w Φ v := by
  have e (x : Ω) : (realized (w x) (Φ x) ∧ drives (w x) (Φ x)) ↔
      (realized (w x) (Φ x) ∧ referenceDrive (w x) (Φ x)) :=
    and_congr_right fun h => allPredecessors _ _ h
  unfold constrained physical
  simp_rw [e]
  apply and_congr_right
  intro h
  rw [limitRewrite _ _ _ (h.mono fun _ g => g.1)]
  have tr : (fun i => ∫⁻ x, ENNReal.ofReal ((Φ x).travel i) ∂P) =
      (fun i => ∫⁻ x, ENNReal.ofReal (travel (Φ x) i) ∂P) := by
    funext i
    exact lintegral_congr_ae (h.mono fun x g => congrArg ENNReal.ofReal (g.2 i).1)
  rw [tr]
#print axioms orderQueue
#print axioms allPredecessors
#print axioms unitMotion
#print axioms process
end Search527
end
noncomputable section
namespace Search527
open Set MeasureTheory Filter
open scoped ENNReal
-- A joint history includes the action ordering at coincident decision times.
-- Busy intervals exclude both endpoints so a zero-duration job is allowed.
def busy (a : Trace) (t : ℝ) := ∃ i, t ∈ Ioo (a.start i) (a.finish i)
def accepts (A : Set Point) (w : Noise) (a : Trace) (q : Set ℕ) (t : ℝ) :
    Action → Prop
  | .idle z => z ∈ A
  | .route i => i ∈ q ∧ a.q t ≠ w.loc i
  | .start i => i ∈ q ∧ a.q t = w.loc i ∧ a.start i = t
  | .work _ => False
def traveling (w : Noise) (a : Trace) (t : ℝ) : Action → Prop
  | .idle z => aiming a t z
  | .route i => aiming a t (w.loc i)
  | .start i => a.start i = t
  | .work i => t ∈ Icc (a.start i) (a.finish i)

-- The policy supplies both its decision epochs and its observed actions.
structure Rule where
  response : History → Action
  epochs : History → Prop
  startAt : ℝ → Point
def runRule (A : Set Point) (p : Rule) (w : Noise) (a : Trace)
    (r : ℝ → ℕ → ℕ → Prop) :=
  a.q 0 = p.startAt w.seed ∧ a.acts 0 0 = Action.idle (a.q 0) ∧
  (∀ i, 0 < w.arrival i ∧ ∃ j, a.acts (a.start i) j = Action.start i ∧
    p.epochs (history w a (a.start i) j (r (a.start i) j))) ∧
  (∀ t, 0 ≤ t → a.q t ∈ A) ∧
  (∀ i t, t ∈ Ioo (a.start i) (a.finish i) → a.acts t 0 = Action.work i) ∧
  (∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), traveling w a t (a.acts t 0)) ∧
  (∀ t k, 0 ≤ t → p.epochs (history w a t k (r t k)) →
    a.acts t k = p.response (history w a t k (r t k)))
def byHistory (A : Set Point) (p : Rule) (w : Noise) (a : Trace)
    (r : ℝ → ℕ → ℕ → Prop) :=
  ∀ t k, 0 ≤ t → ¬busy a t → p.epochs (history w a t k (r t k)) →
    accepts A w a (candidates (history w a t k (r t k))) t (a.acts t k)
def byEvents (A : Set Point) (p : Rule) (w : Noise) (a : Trace)
    (r : ℝ → ℕ → ℕ → Prop) :=
  ∀ t k, 0 ≤ t → ¬busy a t → p.epochs (history w a t k (r t k)) →
    accepts A w a (waitingByOrder w a t k) t (a.acts t k)
def paperRun (A : Set Point) (p : Rule) (w : Noise) (a : Trace)
    (r : ℝ → ℕ → ℕ → Prop) :=
  realized w a ∧ drives w a ∧ runRule A p w a r ∧ byHistory A p w a r
def refRun (A : Set Point) (p : Rule) (w : Noise) (a : Trace)
    (r : ℝ → ℕ → ℕ → Prop) :=
  realized w a ∧ referenceDrive w a ∧ runRule A p w a r ∧ byEvents A p w a r

theorem runEquivalence (A : Set Point) (p : Rule) (w : Noise) (a : Trace)
    (r : ℝ → ℕ → ℕ → Prop) : paperRun A p w a r ↔ refRun A p w a r := by
  unfold paperRun refRun
  apply and_congr_right
  intro h
  rw [allPredecessors _ _ h]
  simp only [byHistory,byEvents,fromObservations,orderQueue w a h]

-- Apply the same sample-wise regularity and release conditions on both
-- sides, including local absolute continuity of q. Preserve unique induction.
variable {Ω : Type} [MeasurableSpace Ω]
def induced (P : Measure Ω) (w : Ω → Noise) (A : Set Point) (p : Rule)
    (r : Ω → ℝ → ℕ → ℕ → Prop) (reg : Ω → Trace → Prop)
    (g : Set Point → Rule → Noise → Trace → (ℝ → ℕ → ℕ → Prop) → Prop)
    (Φ : Ω → Trace) :=
  ∀ᵐ x ∂P, (reg x (Φ x) ∧ g A p (w x) (Φ x) (r x)) ∧
    ∀ a, reg x a → g A p (w x) a (r x) → a = Φ x

theorem allDecisions (P : Measure Ω) (w : Ω → Noise) (A : Set Point) (p : Rule)
    (r : Ω → ℝ → ℕ → ℕ → Prop) (reg : Ω → Trace → Prop)
    (Φ : Ω → Trace) (v : ℝ≥0∞) :
    (induced P w A p r reg paperRun Φ ∧ constrained P w Φ v) ↔
    (induced P w A p r reg refRun Φ ∧ physical P w Φ v) := by
  simp only [induced,runEquivalence,process]

theorem allValues (P : Measure Ω) (w : Ω → Noise) (A : Set Point)
    (r : Ω → ℝ → ℕ → ℕ → Prop) (reg : Ω → Trace → Prop)
    (admitted : Rule → (Ω → Trace) → Prop) :
    {v | ∃ p Φ, admitted p Φ ∧ induced P w A p r reg paperRun Φ ∧ constrained P w Φ v} =
    {v | ∃ p Φ, admitted p Φ ∧ induced P w A p r reg refRun Φ ∧ physical P w Φ v} := by
  ext v
  simp only [mem_setOf_eq,allDecisions]
#print axioms runEquivalence
#print axioms allDecisions
#print axioms allValues
end Search527
end
noncomputable section
namespace Search527
open MeasureTheory Set
open scoped BigOperators ENNReal
-- On any rate-one Poisson stream, let the service mark be a deterministic
-- function of this customer's own arrival gap. This leaves the locations
-- unchanged. The finite-cylinder test below covers every distinct list of
-- customer indices, not only the first two moments.
def cut26 : ℝ := Real.log 2
def mark26 (t : ℝ) : ℝ := if cut26 < t then 2 else 1
def side26 (b : Bool) := {t : ℝ | if b then cut26 < t else ¬cut26 < t}
def weight26 (b : Bool) := if b then Real.exp (-cut26) else 1-Real.exp (-cut26)
theorem marg26 (b : Bool) :
    weight26 b = 1/2 ∧ ∀ t, t ∈ side26 b ↔ mark26 t = (if b then 2 else 1) := by
  constructor
  · cases b <;> norm_num [weight26,cut26,Real.exp_neg,Real.exp_log]
  · intro t
    cases b <;> by_cases ht : cut26 < t <;> simp [side26,mark26,ht] <;> linarith
variable {Ω : Type} [MeasurableSpace Ω]
-- Cylinder probabilities of gaps at the two sets cut out by log 2.
def expCuts26 (P : Measure Ω) (g : ℕ → Ω → ℝ) :=
  ∀ (n : ℕ) (ix : Fin n → ℕ), Function.Injective ix → ∀ b : Fin n → Bool,
    (P {w | ∀ j, g (ix j) w ∈ side26 (b j)}).toReal = ∏ j, weight26 (b j)
theorem iid26 (P : Measure Ω) (g : ℕ → Ω → ℝ) (h : expCuts26 P g)
    (n : ℕ) (ix : Fin n → ℕ) (hi : Function.Injective ix) (b : Fin n → Bool) :
    (P {w | ∀ j, mark26 (g (ix j) w) = if b j then 2 else 1}).toReal =
      ∏ _j : Fin n, (1/2:ℝ) := by
  have e := h n ix hi b
  simp only [fun j => (marg26 (b j)).2,fun j => (marg26 (b j)).1] at e
  exact e
theorem violatesProduct26 (P : Measure Ω) (g : ℕ → Ω → ℝ) (h : expCuts26 P g)
    (i : ℕ) :
    (P {w | cut26 < g i w ∧ mark26 (g i w) = 2}).toReal ≠
    (P {w | cut26 < g i w}).toReal * (P {w | mark26 (g i w) = 2}).toReal := by
  have hp := h 1 (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => true)
  have h2 : (P {w | cut26 < g i w}).toReal = 1/2 := by
    simpa [side26,(marg26 true).1] using hp
  have he : ∀ t, mark26 t = 2 ↔ cut26 < t := by
    intro t; by_cases ht : cut26 < t <;> simp [mark26,ht]
  simp only [he,and_self,h2]
  norm_num
theorem service26 :
    (∀ t, 0 ≤ mark26 t) ∧ (1*weight26 false + 2*weight26 true) = 3/2 ∧
    (1^2*weight26 false + 2^2*weight26 true) = 5/2 ∧
    (∀ t, cut26 < t → ∀ b c : ℝ, c = b + mark26 t → c-b = 2) := by
  refine ⟨fun t => ?_,?_,?_,?_⟩
  · unfold mark26; split <;> norm_num
  · rw [(marg26 false).1,(marg26 true).1]; norm_num
  · rw [(marg26 false).1,(marg26 true).1]; norm_num
  · intro t ht b c h
    rw [h,mark26,if_pos ht];ring
-- An observable difference on any completed schedule: after a long gap,
-- the event that the repair lasted two time units has the full probability
-- of that gap. Under the product law it has half that probability.
theorem observed26 (P : Measure Ω) (g : ℕ → Ω → ℝ) (h : expCuts26 P g)
    (i : ℕ) (b c : Ω → ℝ) (he : ∀ᵐ w ∂P, c w = b w + mark26 (g i w)) :
    (P {w | cut26 < g i w ∧ c w - b w = 2}).toReal = 1/2 ∧
    (P {w | cut26 < g i w ∧ c w - b w = 2}).toReal ≠
      (P {w | cut26 < g i w}).toReal * (P {w | c w - b w = 2}).toReal := by
  have hd : ∀ᵐ w ∂P, c w - b w = mark26 (g i w) := he.mono fun w hw => by rw [hw];ring
  have ha : {w | cut26 < g i w ∧ c w - b w = 2} =ᵐ[P]
      {w | cut26 < g i w ∧ mark26 (g i w) = 2} := by
    filter_upwards [hd] with w hw
    change (cut26 < g i w ∧ c w - b w = 2) = (cut26 < g i w ∧ mark26 (g i w) = 2)
    rw [hw]
  have hh : {w | c w - b w = 2} =ᵐ[P] {w | mark26 (g i w) = 2} := by
    filter_upwards [hd] with w hw
    change (c w - b w = 2) = (mark26 (g i w) = 2)
    rw [hw]
  rw [measure_congr ha,measure_congr hh]
  refine ⟨?_,violatesProduct26 P g h i⟩
  have e : {w | cut26 < g i w ∧ mark26 (g i w) = 2} = {w | cut26 < g i w} := by
    ext w
    exact ⟨fun h => h.1,fun h => ⟨h,if_pos h⟩⟩
  rw [e]
  simpa [side26,(marg26 true).1] using
    h 1 (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => true)
#print axioms observed26
#print axioms marg26
#print axioms iid26
#print axioms violatesProduct26
#print axioms service26
end Search527
end