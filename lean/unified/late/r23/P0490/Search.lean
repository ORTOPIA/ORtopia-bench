import Mathlib.Algebra.BigOperators.Ring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Search490

-- parameters, demandLaw, root. T = 2, L = 1, h = c = 1.
def demand (b : Bool) : ℝ := if b then 2 else 1
def mass (a b z : ℝ) : ℝ := ((if z = a then 1 else 0) + (if z = b then 1 else 0)) / 2
def root (i x : ℝ) : Prop :=
  0 ≤ i ∧ 0 ≤ x ∧ ((∃ b : ℝ, 0 < b ∧ ∀ z, mass 1 2 z = mass 0 b z) → i = 0 ∧ x = 0)
theorem allowed : root 10 0 ∧ root 0 0 ∧
    (∀ z, mass 1 2 z < 1) ∧ ((1:ℝ)^3 + 2^3)/2 = 9/2 := by
  have hn : ¬ ∃ b : ℝ, 0 < b ∧ ∀ z, mass 1 2 z = mass 0 b z := by
    rintro ⟨b, hb, h⟩
    have h0 := h 0
    norm_num [mass, ne_of_lt hb] at h0
  refine ⟨⟨by norm_num, le_rfl, fun h => False.elim (hn h)⟩,
    ⟨le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_, by norm_num⟩
  intro z
  by_cases e : z = 1
  · norm_num [mass, e]
  by_cases f : z = 2 <;> norm_num [mass, e, f]

-- receive, order, cutoff, shift, balance, charge, total.
-- These are the realized orders, so a bound universal in a and b covers all feedback policies.
def stock (i a d : ℝ) := max (i + a - d) 0
def charge (i a d : ℝ) := stock i a d + max (-(i + a - d)) 0
def bill (i a b d e f : ℝ) :=
  let j := stock i 0 d
  charge j a e + charge (stock j a e) b f

lemma bounds (b : Bool) : 1 ≤ demand b ∧ demand b ≤ 2 := by
  cases b <;> norm_num [demand]

theorem separate (d e f : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bill 0 0 0 (demand d) (demand e) (demand f) ≤ 4 ∧
    10 ≤ bill 10 a b (demand d) (demand e) (demand f) ∧
    bill 0 1 0 (demand d) (demand e) (demand f) <
      bill 0 0 0 (demand d) (demand e) (demand f) ∧
    bill 10 a b (demand d) (demand e) (demand f) =
      bill 10 0 0 (demand d) (demand e) (demand f) + 2*a + b := by
  obtain ⟨hd,hd'⟩ := bounds d
  obtain ⟨he,he'⟩ := bounds e
  obtain ⟨hf,hf'⟩ := bounds f
  have h₀ : bill 0 0 0 (demand d) (demand e) (demand f) = demand e + demand f := by
    simp [bill, charge, stock, max_eq_right (show -demand d ≤ 0 by linarith),
      max_eq_right (show -demand e ≤ 0 by linarith), max_eq_right (show -demand f ≤ 0 by linarith),
      max_eq_left (show 0 ≤ demand e by linarith), max_eq_left (show 0 ≤ demand f by linarith)]
  have h₁ : bill 0 1 0 (demand d) (demand e) (demand f) = demand e - 1 + demand f := by
    simp [bill, charge, stock, max_eq_right (show -demand d ≤ 0 by linarith),
      max_eq_right (show 1 - demand e ≤ 0 by linarith), max_eq_right (show -demand f ≤ 0 by linarith),
      max_eq_left (show 0 ≤ demand e - 1 by linarith), max_eq_left (show 0 ≤ demand f by linarith)]
  have hi (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      bill 10 u v (demand d) (demand e) (demand f) =
      20 - 2 * demand d - 2 * demand e - demand f + 2*u + v := by
    simp only [bill, charge, stock, add_zero,
      max_eq_left (show 0 ≤ 10 - demand d by linarith),
      max_eq_left (show 0 ≤ 10 - demand d + u - demand e by linarith),
      max_eq_right (show -(10 - demand d + u - demand e) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 10 - demand d + u - demand e + v - demand f by linarith),
      max_eq_right (show -(10 - demand d + u - demand e + v - demand f) ≤ 0 by linarith)]
    ring
  rw [h₀, h₁, hi a b ha hb, hi 0 0 le_rfl le_rfl]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
def expected (i : ℝ) (a b : Ω → ℝ) (d e f : Ω → Bool) :=
  ∫⁻ w, ENNReal.ofReal (bill i (a w) (b w) (demand (d w)) (demand (e w)) (demand (f w))) ∂P

-- Uniform even in the choice of coupling, hence also for joint with i.i.d. demands and fresh seeds.
theorem expected_gap (a b : Ω → ℝ) (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w)
    (d e f : Ω → Bool) :
    expected P 0 (fun _ => 0) (fun _ => 0) d e f ≤ ENNReal.ofReal 4 ∧
    ENNReal.ofReal 10 ≤ expected P 10 a b d e f := by
  constructor
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal 4 ∂P := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal (separate (d w) (e w) (f w) (a w) (b w) (ha w) (hb w)).1
      _ = _ := by simp
  · calc
      _ = ∫⁻ _w, ENNReal.ofReal 10 ∂P := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal (separate (d w) (e w) (f w) (a w) (b w) (ha w) (hb w)).2.1

#print axioms allowed
#print axioms separate
#print axioms expected_gap
end Search490

-- Start of r23 mathematical audit
namespace R23Inventory
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

-- Zero-based periods and slots: the positive lead time is L+1.
abbrev State (L : ℕ) := ℝ × (Fin (L+1) → ℝ)
structure Rule (L : ℕ) where
  f : ℕ → State L × ℝ → ℝ
  b : ∀ t, Measurable (f t)
  pos : ∀ t x, 0 ≤ f t x
variable {L : ℕ}
def order (T : ℕ) (π : Rule L) (u : ℕ → ℝ) (t : ℕ) (s : State L) :=
  if t < T then π.f t (s,u t) else 0
def receive (s : State L) := s.1 + s.2 0
def lost (s : State L) (d : ℝ) := max (d-receive s) 0
def shift (s : State L) (a : ℝ) (i : Fin (L+1)) :=
  if h : i.val < L then s.2 ⟨i.val+1,by omega⟩ else a
def move (s : State L) (a d : ℝ) : State L := (max (receive s-d) 0,shift s a)
def charge (h c : ℝ) (s : State L) (d : ℝ) := h * max (receive s-d) 0 + c * lost s d
def path (T : ℕ) (π : Rule L) (u d : ℕ → ℝ) (s : State L) : ℕ → State L
  | 0 => s
  | t+1 =>
    let prev := path T π u d s t
    move prev (order T π u t prev) (d t)

variable (T : ℕ) (π : Rule L) (u d : ℕ → ℝ) (s : State L)
theorem exclusive (a v : ℝ) : 0 ≤ (move s a v).1 ∧ 0 ≤ lost s v ∧
    (move s a v).1 * lost s v = 0 ∧
    (move s a v).1 - lost s v = receive s - v := by
  simp only [move,lost]
  rcases le_total (receive s) v with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    exact ⟨le_rfl,sub_nonneg.mpr h,zero_mul _,by ring⟩
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    exact ⟨sub_nonneg.mpr h,le_rfl,mul_zero _,by ring⟩

theorem delayed (n k i : ℕ) (h : i+k ≤ L) :
    (path T π u d s (n+k)).2 ⟨i,by omega⟩ = (path T π u d s n).2 ⟨i+k,by omega⟩ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show n+k.succ = (n+k)+1 by omega,path]
    simp only [move,shift,dif_pos (show i < L by omega)]
    exact (ih (i+1) (by omega)).trans (congrArg _ (Fin.ext (by dsimp; omega)))

theorem arrival (n : ℕ) :
    (path T π u d s (n+(L+1))).2 0 = order T π u n (path T π u d s n) ∧
    (T ≤ n → (path T π u d s (n+(L+1))).2 0 = 0) := by
  have fact := delayed T π u d s (n+1) L 0 (by omega)
  rw [show n+1+L=n+(L+1) by omega] at fact
  change (path T π u d s (n+(L+1))).2 0 = (path T π u d s (n+1)).2 ⟨0+L,by omega⟩ at fact
  rw [fact,path]
  simp [move,shift]
  intro hn
  simp [order,not_lt.mpr hn]

theorem nonanticipating (u' d' : ℕ → ℝ) (t : ℕ)
    (pastD : ∀ k, k < t → d k = d' k)
    (pastU : ∀ k, k < t → u k = u' k) :
    path T π u d s t = path T π u' d' s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp := ih (fun k hk => pastD k (by omega)) (fun k hk => pastU k (by omega))
    rw [path,path]
    simp only [hp,order,pastU t (by omega),pastD t (by omega)]

def graph (x : ℕ → State L) := x 0 = s ∧ ∀ t,
    (x (t+1)).1 = max (receive (x t)-d t) 0 ∧
    (x (t+1)).2 (Fin.last L) = order T π u t (x t) ∧
    ∀ i : Fin L, (x (t+1)).2 i.castSucc = (x t).2 i.succ

theorem graph_iff (x : ℕ → State L) : graph T π u d s x ↔ x = path T π u d s := by
  constructor
  · rintro ⟨h₀,he⟩
    funext t
    induction t with
    | zero => exact h₀
    | succ t ih =>
      rw [path]
      dsimp only
      rw [← ih]
      refine Prod.ext (he t).1 ?_
      funext i
      cases i using Fin.lastCases with
      | last => simpa [move,shift] using (he t).2.1
      | cast i => simpa [move,shift,i.isLt] using (he t).2.2 i
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro t
    refine ⟨rfl,?_,?_⟩
    · simp [path,move,shift]
    · intro i
      simp [path,move,shift,i.isLt]
      rfl

variable {Ω : Type} [MeasurableSpace Ω]
def total (P : Measure Ω) (h c : ℝ) (D : Ω → ℕ → ℝ) (X : Ω → ℕ → State L) :=
  ∫⁻ w, ENNReal.ofReal (∑ t ∈ Finset.Ico (L+1) (T+(L+1)),
    charge h c (X w t) (D w t)) ∂P
theorem same_bill (P : Measure Ω) (h c : ℝ) (U D : Ω → ℕ → ℝ) (X : Ω → ℕ → State L)
    (valid : ∀ w, graph T π (U w) (D w) s (X w)) :
    total T P h c D X = total T P h c D (fun w => path T π (U w) (D w) s) := by
  have eq : X = fun w => path T π (U w) (D w) s :=
    funext fun w => (graph_iff _ _ _ _ _ _).mp (valid w)
  rw [eq]
#print axioms exclusive
#print axioms delayed
#print axioms arrival
#print axioms nonanticipating
#print axioms graph_iff
#print axioms same_bill
end
end R23Inventory
