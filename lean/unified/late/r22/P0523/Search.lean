import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
noncomputable section
namespace Search523
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- band, amount; allow coincident reset levels and equality at caps.
structure Band where
  q : ℝ
  Q : ℝ
  S : ℝ
  M : ℝ
  u : ℝ
  d : ℝ
  limits : 0 < q ∧ q ≤ Q ∧ Q < S ∧ S ≤ M ∧ q ≤ u ∧ S-Q ≤ d

structure Tape where
  t : ℕ → ℝ
  post : ℕ → ℝ
  impulse : ℕ → ℝ
def initial (b : Band) (x : ℝ) :=
  if x ≤ 0 then b.q-x else if x < b.S then 0 else b.Q-x
def pre (X : ℝ → ℝ) (a : Tape) (n : ℕ) (t : ℝ) :=
  a.post n + X t - X (a.t n)
def hits (b : Band) (X : ℝ → ℝ) (a : Tape) (n : ℕ) :=
  {t | a.t n < t ∧ (pre X a n t = 0 ∨ pre X a n t = b.S)}

-- trigger, reset: on the full-measure set of actual finite boundary hits.
def follows (b : Band) (X : ℝ → ℝ) (a : Tape) :=
  a.t 0 = 0 ∧ a.impulse 0 = initial b (X 0) ∧ a.post 0 = X 0 + a.impulse 0 ∧
  ∀ n, IsLeast (hits b X a n) (a.t (n+1)) ∧
    a.impulse (n+1) = (if pre X a n (a.t (n+1)) = 0 then b.q else -(b.S-b.Q)) ∧
    a.post (n+1) = pre X a n (a.t (n+1)) + a.impulse (n+1)

theorem unique (b : Band) (X : ℝ → ℝ) (a e : Tape)
    (ha : follows b X a) (he : follows b X e) : a = e := by
  have h : ∀ n, a.t n = e.t n ∧ a.impulse n = e.impulse n ∧ a.post n = e.post n := by
    intro n
    induction n with
    | zero =>
      have hi := ha.2.1.trans he.2.1.symm
      exact ⟨ha.1.trans he.1.symm,hi,by rw [ha.2.2.1,he.2.2.1,hi]⟩
    | succ n ih =>
      obtain ⟨ta,ia,pa⟩ := ha.2.2.2 n
      obtain ⟨te,ie,pe⟩ := he.2.2.2 n
      have hp : pre X a n = pre X e n := by
        funext t
        simp only [pre,ih.1,ih.2.2]
      have hs : hits b X a n = hits b X e n := by simp only [hits,hp,ih.1]
      rw [hs] at ta
      have ht := ta.unique te
      have hi : a.impulse (n+1) = e.impulse (n+1) := by rw [ia,ie,hp,ht]
      exact ⟨ht,hi,by rw [pa,pe,hp,hi,ht]⟩
  have ht := funext fun n => (h n).1
  have hi := funext fun n => (h n).2.1
  have hp := funext fun n => (h n).2.2
  cases a
  cases e
  simp only [Tape.mk.injEq]
  exact ⟨ht,hp,hi⟩

structure Cost where
  h : ℝ
  K : ℝ
  k : ℝ
  L : ℝ
  l : ℝ
  v : ℝ
  μ : ℝ

def fees (c : Cost) (x : ℝ) :=
  if 0 < x then c.K+c.k*x else if x < 0 then c.L-c.l*x else 0
def inventory (X : ℝ → ℝ) (a : Tape) (t : ℝ) :=
  X t + ∑' n, (if a.t n ≤ t then a.impulse n else 0)
def cumulative (c : Cost) (X : ℝ → ℝ) (a : Tape) (t : ℝ) :=
  (∫ s in Icc 0 t, c.h * inventory X a s) +
  ∑' n : ℕ, (if a.t (n+1) ≤ t then fees c (a.impulse (n+1)) else 0)

-- average: evaluate the random ratio inside the expectation, deterministic
-- horizon outside. No interchange of stopping-time expectation and division.
variable {Ω : Type} [MeasurableSpace Ω]
def averages (c : Cost) (P : Measure Ω) (X : Ω → ℝ → ℝ) (A : Ω → Tape) :=
  (limsup (fun n : ℕ => ∫ w, cumulative c (X w) (A w) ((A w).t (n+1)) /
    (A w).t (n+1) ∂P) atTop,
   limsup (fun t : ℝ => (∫ w, cumulative c (X w) (A w) t ∂P)/t) atTop)

theorem pathCost (b : Band) (c : Cost) (P : Measure Ω) (X : Ω → ℝ → ℝ)
    (A E : Ω → Tape) (ha : ∀ᵐ w ∂P, follows b (X w) (A w))
    (he : ∀ᵐ w ∂P, follows b (X w) (E w)) :
    averages c P X A = averages c P X E := by
  have h : ∀ᵐ w ∂P, A w = E w :=
    (ha.and he).mono (fun w hw => unique b (X w) _ _ hw.1 hw.2)
  unfold averages
  apply Prod.ext
  · dsimp only
    congr 1
    funext n
    exact integral_congr_ae (h.mono fun w hw => by simp only [hw])
  · dsimp only
    congr 1
    funext t
    congr 1
    exact integral_congr_ae (h.mono fun w hw => by simp only [hw])

-- drift / nodrift and rate vs equation (39). Here C,D can in particular
-- be the exponential differences in increments.
theorem nonzeroBranch (q Q S s C D h K k L l v μ : ℝ) :
    h*(((S^2-Q^2)*C-q^2*D)/(2*(s*C-q*D))-v/(2*μ)) +
    (K+k*q)*(μ*D/(s*C-q*D)) + (L+l*s)*(μ*C/(s*C-q*D)) =
    h*((S^2-Q^2)*C/(2*(s*C-q*D))-q^2*D/(2*(s*C-q*D))-v/(2*μ)) +
    ((L+l*s)*C+(K+k*q)*D)*μ/(s*C-q*D) := by ring

theorem zeroBranch (b : Band) (K k L l v : ℝ) :
    let s := b.S-b.Q
    let a := v/(2*b.S-s-b.q)
    (K+k*b.q)*(a/b.q)+(L+l*s)*(a/s) =
      ((K/b.q)+k)*v/(2*b.S-s-b.q)+((L/s)+l)*v/(2*b.S-s-b.q) := by
  dsimp
  obtain ⟨h0,h1,h2,_⟩ := b.limits
  have hq : b.q ≠ 0 := ne_of_gt h0
  have hs : b.S-b.Q ≠ 0 := by linarith
  have hd : 2*b.S-(b.S-b.Q)-b.q ≠ 0 := by linarith
  field_simp
  <;> ring
#print axioms unique
#print axioms pathCost
#print axioms nonzeroBranch
#print axioms zeroBranch
end Search523
end
