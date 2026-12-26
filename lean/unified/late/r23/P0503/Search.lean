import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
noncomputable section
namespace Search503

-- samples and exact. Both jitter terms are included, even when the first line was skipped.
theorem deadline (e M : ℕ) (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1/4) :
    ((e:ℝ)+x ≤ (M:ℝ)+1/2 ↔ e ≤ M) := by
  constructor
  · intro h₁
    by_contra h₂
    have h₃ : (M:ℝ) + 1 ≤ (e:ℝ) := by exact_mod_cast (show M+1 ≤ e by omega)
    linarith
  · intro h₁
    have h₂ : (e:ℝ) ≤ M := by exact_mod_cast h₁
    linarith

def cost (a : Bool) (s : Fin 4) : ℕ :=
  if a then s.val + 4 else if s.val < 2 then s.val + 2 else s.val + 7
structure Data where
  M : ℕ
  next : ℕ → ℕ → Bool → ℕ
  weight : ℕ → ℕ → Bool → Fin 4 → ℕ
  total : ∀ k j a, (∑ s, weight k j a s) = 32

variable (d : Data)
-- reachable is equality by recursion, not a free containing set.
def reach : ℕ → ℕ → ℕ → Prop
  | 0,j,e => j = 0 ∧ e = 0
  | k+1,j,e => ∃ i t a s, reach k i t ∧ 0 < d.weight k i a s ∧
    d.next k i a = j ∧ t+cost a s = e ∧ e ≤ d.M

theorem reach_bound (k j e : ℕ) (h : reach d k j e) :
    2*k ≤ e ∧ e ≤ d.M := by
  induction k generalizing j e with
  | zero =>
    simp [reach] at h
    simp [h.2]
  | succ k ih =>
    rw [reach] at h
    obtain ⟨i,t,a,s,h,_,_,he,hm⟩ := h
    have ht := (ih i t h).1
    have hs : 2 ≤ cost a s := by
      unfold cost
      split
      · omega
      · split <;> omega
    exact ⟨by omega,hm⟩

-- terminal and optimal. n is layers left, k is the current layer.
def avg (k j : ℕ) (a : Bool) (v : Fin 4 → ℝ) : ℝ :=
  ∑ s, ((d.weight k j a s : ℝ)/32) * v s
def value : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,_,_,e => if e ≤ d.M then 1 else 0
  | n+1,k,j,e =>
    max (avg d k j false (fun s => value n (k+1) (d.next k j false) (e+cost false s)))
        (avg d k j true (fun s => value n (k+1) (d.next k j true) (e+cost true s)))

-- The choice can depend on the history. After splitting by choice and by outcome,
-- the conditional continuation can be different for every pair. Leftover mass skips both.
inductive Hist : ℕ → ℕ → ℕ → ℕ → ℝ → Prop
  | terminal (k j e) : Hist 0 k j e (if e ≤ d.M then 1 else 0)
  | step (n k j e : ℕ) (p q : ℝ) (v : Bool → Fin 4 → ℝ)
      (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1)
      (cont : ∀ a s, Hist n (k+1) (d.next k j a) (e+cost a s) (v a s)) :
      Hist (n+1) k j e (p*avg d k j false (v false) + q*avg d k j true (v true))

theorem domination {n k j e v} (h : Hist d n k j e v) :
    0 ≤ v ∧ v ≤ value d n k j e := by
  induction h with
  | terminal k j e =>
    rw [value]
    split <;> norm_num
  | step n k j e p q v hp hq hs cont ih =>
    let w := fun a s => value d n (k+1) (d.next k j a) (e+cost a s)
    have aux (a : Bool) : 0 ≤ avg d k j a (v a) ∧
        avg d k j a (v a) ≤ avg d k j a (w a) := by
      constructor
      · exact Finset.sum_nonneg fun s _ => mul_nonneg
          (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (ih a s).1
      · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih a s).2
          (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    let m := max (avg d k j false (w false)) (avg d k j true (w true))
    have h₀ : avg d k j false (v false) ≤ m := (aux false).2.trans (le_max_left _ _)
    have h₁ : avg d k j true (v true) ≤ m := (aux true).2.trans (le_max_right _ _)
    refine ⟨add_nonneg (mul_nonneg hp (aux false).1) (mul_nonneg hq (aux true).1), ?_⟩
    rw [value]
    change _ ≤ m
    have hm := (aux false).1.trans h₀
    nlinarith [mul_le_mul_of_nonneg_left h₀ hp, mul_le_mul_of_nonneg_left h₁ hq,
      mul_le_mul_of_nonneg_right hs hm]

theorem attainable (n k j e) : Hist d n k j e (value d n k j e) := by
  induction n generalizing k j e with
  | zero => rw [value]; exact Hist.terminal _ _ _
  | succ n ih =>
    let v := fun a s => value d n (k+1) (d.next k j a) (e+cost a s)
    have hv : ∀ a s, Hist d n (k+1) (d.next k j a) (e+cost a s) (v a s) :=
      fun _ _ => ih _ _ _
    rw [value]
    rcases le_total (avg d k j false (v false)) (avg d k j true (v true)) with h|h
    · rw [max_eq_right h]
      simpa only [zero_mul,zero_add,one_mul] using
        (Hist.step n k j e 0 1 v le_rfl (by norm_num) (by norm_num) hv)
    · rw [max_eq_left h]
      simpa only [zero_mul,add_zero,one_mul] using
        (Hist.step n k j e 1 0 v (by norm_num) le_rfl (by norm_num) hv)
#print axioms deadline
#print axioms reach_bound
#print axioms domination
#print axioms attainable
end Search503

namespace Search503.RealTime
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]
-- Two departure jitters and the independent within-bin ride draw. Class s
-- has probability weight/32 and is integrated outside these three draws.
structure Draw (Ω : Type) [MeasurableSpace Ω] where
  L : ℕ
  dim : 6 ≤ L ∧ L ≤ 89
  ε : ℝ
  width : 0 < ε ∧ 8*L*ε = 1
  μ : Measure Ω
  law : IsProbabilityMeasure μ
  wait : Ω → Bool → ℝ
  trip : Ω → ℝ
  support : ∀ᵐ w ∂μ, (∀ a, wait w a ∈ Icc 0 ε) ∧ trip w ∈ Icc 0 ε

def uniform (g : Draw Ω) : Prop :=
  ∀ A B C : Set ℝ, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    (g.μ {w | g.wait w false ∈ A ∧ g.wait w true ∈ B ∧ g.trip w ∈ C}).toReal =
    ((volume (A ∩ Icc 0 g.ε)).toReal / g.ε) * ((volume (B ∩ Icc 0 g.ε)).toReal / g.ε) *
    ((volume (C ∩ Icc 0 g.ε)).toReal / g.ε)
def waitPdf (g : Draw Ω) (a : Bool) (t : ℝ) :=
  let j : ℝ := if a then 2 else 1
  if t ∈ Icc j (j+g.ε) then 1/g.ε else 0
def ridePdf (g : Draw Ω) (d : Data) (k j : ℕ) (a : Bool) (t : ℝ) :=
  ∑ s, let b := (cost a s:ℝ) - (if a then 2 else 1)
       if t ∈ Icc b (b+g.ε) then (d.weight k j a s:ℝ)/32/g.ε else 0

-- A decision at the first stop sees its own wait only. The second may see
-- both waits, never the ride draw. No choice of a line after the outcome.
structure Decision where
  first : ℝ → Bool
  second : ℝ → ℝ → Bool
def board (g : Draw Ω) (a : Decision) (w : Ω) : Option Bool :=
  if a.first (g.wait w false) then some false
  else if a.second (g.wait w false) (g.wait w true) then some true else none
def earnings (g : Draw Ω) (d : Data) (k j : ℕ) (a : Decision)
    (v : Ω → Bool → Fin 4 → ℝ) (w : Ω) :=
  match board g a w with
  | none => 0
  | some b => avg d k j b (v w b)
inductive RealHist (g : Draw Ω) (d : Data) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | terminal (k j e : ℕ) (x : ℝ) :
    RealHist g d 0 k j e x (if (e:ℝ)+x ≤ d.M+(1/2:ℝ) then 1 else 0)
  | step (n k j e : ℕ) (x : ℝ) (a : Decision) (v : Ω → Bool → Fin 4 → ℝ)
      (hi : Integrable (earnings g d k j a v) g.μ)
      (hc : ∀ w b s, RealHist g d n (k+1) (d.next k j b) (e+cost b s)
        (x+g.wait w b+g.trip w) (v w b s)) :
      RealHist g d (n+1) k j e x (∫ w, earnings g d k j a v w ∂g.μ)

theorem below (g : Draw Ω) (d : Data) {n k j e : ℕ} {x v : ℝ}
    (h : RealHist g d n k j e x v) (hx : 0 ≤ x)
    (budget : x+2*(n:ℝ)*g.ε ≤ 1/4) : v ≤ value d n k j e := by
  letI := g.law
  induction h with
  | terminal k j e x =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at budget
    simp only [deadline e d.M x hx budget, value, le_refl]
  | step n k j e x a v hi hc ih =>
    have pos := (domination d (attainable d (n+1) k j e)).1
    have upper := integral_mono_ae hi (integrable_const (value d (n+1) k j e) (μ:=g.μ))
    apply le_trans (upper ?_)
    · simp
    filter_upwards [g.support] with w hw
    unfold earnings
    cases board g a w with
    | none => exact pos
    | some b =>
      have h1 := (hw.1 b).1
      have h2 := (hw.1 b).2
      have h3 := hw.2.1
      have h4 := hw.2.2
      have hb : avg d k j b (v w b) ≤ avg d k j b
          (fun s => value d n (k+1) (d.next k j b) (e+cost b s)) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        apply ih w b s (by linarith)
        push_cast at budget
        linarith
      rw [value]
      cases b
      · exact hb.trans (le_max_left _ _)
      · exact hb.trans (le_max_right _ _)

-- In the real waiting model, the first bus always arrives before the other.
theorem order (g : Draw Ω) :
    ∀ᵐ w ∂g.μ, 1 + g.wait w false < 2 + g.wait w true := by
  filter_upwards [g.support] with w hw
  have hl : (6:ℝ) ≤ g.L := by exact_mod_cast g.dim.1
  have hh := mul_le_mul_of_nonneg_right hl g.width.1.le
  linarith [g.width.2,(hw.1 false).2,(hw.1 true).1]

theorem zeroAfter (d : Data) (n k j e : ℕ) (h : d.M < e+2*n) :
    value d n k j e = 0 := by
  induction n generalizing k j e with
  | zero =>
    rw [value,if_neg (by omega)]
  | succ n ih =>
    have hz (a : Bool) : avg d k j a (fun s =>
        value d n (k+1) (d.next k j a) (e+cost a s)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      have hc : 2 ≤ cost a s := by
        unfold cost
        split
        · omega
        · split <;> omega
      dsimp only
      rw [ih _ _ _ (by omega), mul_zero]
    rw [value,hz,hz,max_self]

#print axioms below
#print axioms order
#print axioms zeroAfter
end Search503.RealTime


namespace Search503.RealTime
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]
theorem realize (g : Draw Ω) (d : Data)
    (inside : ∀ w, (∀ a, g.wait w a ∈ Icc 0 g.ε) ∧ g.trip w ∈ Icc 0 g.ε)
    (n k j e : ℕ) (x : ℝ) (hx : 0 ≤ x) (ht : x+2*(n:ℝ)*g.ε ≤ 1/4) :
    RealHist g d n k j e x (value d n k j e) := by
  letI := g.law
  induction n generalizing k j e x with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at ht
    simpa only [value,deadline e d.M x hx ht] using (RealHist.terminal (g:=g) (d:=d) k j e x)
  | succ n ih =>
    let v : Ω → Bool → Fin 4 → ℝ := fun _ b s =>
      value d n (k+1) (d.next k j b) (e+cost b s)
    have hs : ∀ w b s, RealHist g d n (k+1) (d.next k j b) (e+cost b s)
        (x+g.wait w b+g.trip w) (v w b s) := by
      intro w b s
      have h1 := (inside w).1 b
      have h2 := (inside w).2
      apply ih _ _ _ _ (by linarith [h1.1,h2.1])
      push_cast at ht
      linarith [h1.2,h2.2]
    let f := fun b => avg d k j b (fun s =>
      value d n (k+1) (d.next k j b) (e+cost b s))
    have plan (b : Bool) : RealHist g d (n+1) k j e x (f b) := by
      let a : Decision := ⟨fun _ => !b,fun _ _ => true⟩
      have hf : earnings g d k j a v = fun _ => f b := by
        cases b <;> rfl
      have hi : Integrable (earnings g d k j a v) g.μ := by
        rw [hf]
        exact integrable_const _
      have h := RealHist.step n k j e x a v hi hs
      simpa [hf] using h
    rw [value]
    change RealHist _ _ _ _ _ _ _ (max (f false) (f true))
    rcases le_total (f false) (f true) with h|h
    · rw [max_eq_right h]; exact plan true
    · rw [max_eq_left h]; exact plan false
#print axioms realize
end Search503.RealTime


namespace Search503.RealTime
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω]

theorem realTimeBest (g : Draw Ω) (d : Data)
    (inside : ∀ w, (∀ a, g.wait w a ∈ Icc 0 g.ε) ∧ g.trip w ∈ Icc 0 g.ε) :
    IsGreatest {v | RealHist g d g.L 0 0 0 0 v} (value d g.L 0 0 0) := by
  have budget : 0 + 2*(g.L:ℝ)*g.ε ≤ 1/4 := by linarith [g.width.2]
  exact ⟨realize g d inside _ _ _ _ _ le_rfl budget, fun _ hv => below g d hv le_rfl budget⟩

#print axioms realTimeBest
end Search503.RealTime

