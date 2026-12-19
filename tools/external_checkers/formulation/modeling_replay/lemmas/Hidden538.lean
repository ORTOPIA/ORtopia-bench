import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace ClaudeBlocks538
open scoped BigOperators
noncomputable section

variable {B I J : Type} [Fintype I] [Fintype J]
abbrev Dist (A : Type) [Fintype A] := {p : A → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}
abbrev Policy (I J A : Type) [Fintype A] := List (I × J) → Dist A
structure Dynamics (B I J : Type) where
  step : B → I × J → B
  reward : B → I × J → ℝ

def post (d : Dynamics B I J) : B → List (I × J) → B
  | b, [] => b
  | b, a::h => post d (d.step b a) h

def shift {A : Type} [Fintype A] (p : Policy I J A) (h : List (I × J)) : Policy I J A :=
  fun w => p (h++w)
theorem shiftAppend {A : Type} [Fintype A] (p : Policy I J A) (h w : List (I×J)) :
    shift (shift p h) w = shift p (h++w) := by funext z; simp [shift,List.append_assoc]

def cum (d : Dynamics B I J) (b : B) (p : Policy I J I) (q : Policy I J J) : ℕ → ℝ
  | 0 => 0
  | n+1 => ∑ i, ∑ j, ((p []).val i * (q []).val j) *
      (d.reward b (i,j) + cum d (d.step b (i,j)) (shift p [(i,j)]) (shift q [(i,j)]) n)

theorem weights (p : Dist I) (q : Dist J) (w : ℝ) :
    (∑ i, ∑ j, (p.val i * q.val j) * w) = w := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul,p.property.2,one_mul,← Finset.sum_mul,q.property.2,one_mul]


end
end ClaudeBlocks538

namespace ClaudeKernel538
open ClaudeBlocks538
open scoped BigOperators
noncomputable section
variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
abbrev Prior (K : Type) [Fintype K] := stdSimplex ℝ K
abbrev Kernel (K I J : Type) [Fintype K] := K → I × J → ClaudeBlocks538.Dist K
def mix (b : Prior K) (f : K → ℝ) := ∑ k, b.val k*f k

def next (P : Kernel K I J) (b : Prior K) (a : I × J) : Prior K :=
  ⟨fun h => ∑ k, b.val k*(P k a).val h, fun h => Finset.sum_nonneg (fun k _ =>
    mul_nonneg (b.property.1 k) ((P k a).property.1 h)), by
      rw [Finset.sum_comm]
      simpa only [←Finset.mul_sum, (P _ _).property.2, mul_one] using b.property.2⟩

def game (P : Kernel K I J) (r : K → I × J → ℝ) : Dynamics (Prior K) I J :=
  ⟨next P, fun b a => mix b (fun k => r k a)⟩

theorem propagate (P : Kernel K I J) (b : Prior K) (a : I × J) (f : K → ℝ) :
    mix (next P b a) f = mix b (fun k => ∑ h, (P k a).val h*f h) := by
  unfold mix next
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem actionMix (b : Prior K) (w : I → J → ℝ) (f : I → J → K → ℝ) :
    (∑ i, ∑ j, w i j*mix b (f i j)) = mix b (fun k => ∑ i,∑ j,w i j*f i j k) := by
  unfold mix
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i,∑ j,∑ k,b.val k*(w i j*f i j k) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ i,∑ k,∑ j,b.val k*(w i j*f i j k) := by
      apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm

-- Conditional on the initial hidden state, sum over both independent public
-- actions, then over the next hidden state, exactly as in F_law and F_gamma.
def hidden (P : Kernel K I J) (r : K → I × J → ℝ) :
    ℕ → Policy I J I → Policy I J J → K → ℝ
  | 0, _, _, _ => 0
  | n+1, s,t,k => ∑ i,∑ j, ((s []).val i*(t []).val j)*
      (r k (i,j) + ∑ h, (P k (i,j)).val h*hidden P r n (shift s [(i,j)]) (shift t [(i,j)]) h)

theorem law (P : Kernel K I J) (r : K → I × J → ℝ) (n : ℕ)
    (b : Prior K) (s : Policy I J I) (t : Policy I J J) :
    cum (game P r) b s t n = mix b (hidden P r n s t) := by
  induction n generalizing b s t with
  | zero => simp [cum,hidden,mix]
  | succ n ih =>
    change (∑ i, ∑ j, ((s []).val i*(t []).val j)*(mix b (fun k => r k (i,j)) + cum (game P r) (next P b (i,j)) (shift s [(i,j)]) (shift t [(i,j)]) n)) = _
    simp_rw [ih,propagate]
    have addmix (f g : K → ℝ) : mix b f+mix b g=mix b (fun k=>f k+g k) := by
      simp only [mix,mul_add,Finset.sum_add_distrib]
    simp_rw [addmix]
    exact actionMix _ _ _

theorem hiddenBounds (P : Kernel K I J) (r : K → I × J → ℝ)
    (hr : ∀ k a, 0≤r k a ∧ r k a≤1) (n : ℕ) (s : Policy I J I) (t : Policy I J J) (k : K) :
    0 ≤ hidden P r n s t k ∧ hidden P r n s t k ≤ n := by
  induction n generalizing s t k with
  | zero => simp [hidden]
  | succ n ih =>
    have inner (i : I) (j : J) :
        0 ≤ (∑ h, (P k (i,j)).val h * hidden P r n (shift s [(i,j)]) (shift t [(i,j)]) h) ∧
        (∑ h, (P k (i,j)).val h * hidden P r n (shift s [(i,j)]) (shift t [(i,j)]) h) ≤ (n:ℝ) := by
      constructor
      · exact Finset.sum_nonneg fun h _ => mul_nonneg ((P k _).property.1 h) (ih _ _ h).1
      · calc
          _ ≤ ∑ h,(P k (i,j)).val h*(n:ℝ) := Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (ih _ _ h).2 ((P k _).property.1 h)
          _ = _ := by rw [←Finset.sum_mul,(P k _).property.2,one_mul]
    constructor
    · exact Finset.sum_nonneg fun i _=> Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg ((s []).property.1 _) ((t []).property.1 _))
         (add_nonneg (hr k _).1 (inner i j).1)
    · calc
        _ ≤ ∑ i,∑ j,((s []).val i*(t []).val j)*(1+(n:ℝ)) := by
          unfold hidden
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (add_le_add (hr k _).2 (inner i j).2)
              (mul_nonneg ((s []).property.1 _) ((t []).property.1 _))
        _ = _ := by rw [weights]; push_cast; ring

theorem avgLaw (P : Kernel K I J) (r : K → I × J → ℝ) (n : ℕ)
    (b : Prior K) (s : Policy I J I) (t : Policy I J J) :
    cum (game P r) b s t n / n = mix b (fun k=>hidden P r n s t k / n) := by
  rw [law]; simp only [mix, Finset.sum_div, mul_div_assoc]

theorem avgBounds (P : Kernel K I J) (r : K → I × J → ℝ)
    (hr : ∀ k a, 0≤r k a ∧ r k a≤1) (n : ℕ)
    (s : Policy I J I) (t : Policy I J J) (k : K) :
    0 ≤ hidden P r n s t k/n ∧ hidden P r n s t k/n ≤ 1 := by
  have h:=hiddenBounds P r hr n s t k
  cases n with
  | zero => simp
  | succ n =>
    have hp : (0:ℝ) < ↑(n+1) := by exact_mod_cast Nat.zero_lt_succ n
    exact ⟨div_nonneg h.1 hp.le,(div_le_one hp).2 h.2⟩
theorem mixUnit (b : Prior K) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) :
    0 ≤ mix b f ∧ mix b f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (b.property.1 k) (hf k).1
  · calc
      _ ≤ ∑ k, b.val k*1 := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf k).2 (b.property.1 k)
      _ = _ := by simpa only [mul_one] using b.property.2

theorem gameUnit (P : Kernel K I J) (r : K → I × J → ℝ)
    (hr : ∀ k a, 0≤r k a ∧ r k a≤1) (b : Prior K) (a : I × J) :
    0 ≤ (game P r).reward b a ∧ (game P r).reward b a ≤ 1 := mixUnit b _ (fun k=>hr k a)

theorem cumUnit (P : Kernel K I J) (r : K → I × J → ℝ)
    (hr : ∀ k a, 0≤r k a ∧ r k a≤1) (n : ℕ) (b : Prior K) (s : Policy I J I) (t : Policy I J J) :
    0 ≤ cum (game P r) b s t n/n ∧ cum (game P r) b s t n/n ≤ 1 := by
  rw [avgLaw]; exact mixUnit b _ (avgBounds P r hr n s t)
#print axioms law
#print axioms gameUnit
#print axioms cumUnit
#print axioms avgLaw
#print axioms avgBounds
end
end ClaudeKernel538
