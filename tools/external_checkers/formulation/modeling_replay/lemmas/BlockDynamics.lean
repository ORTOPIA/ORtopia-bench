import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace ClaudeBlocks538
open scoped BigOperators
noncomputable section

def start : ℕ → ℕ
  | 0 => 0
  | n+1 => start n + (n+1)
theorem startLt (n : ℕ) : start n < start (n+1) := by rw [start]; omega
theorem startMono : StrictMono start := strictMono_nat_of_lt_succ startLt
theorem startBig (n : ℕ) : n ≤ start n := by
  induction n with
  | zero => simp [start]
  | succ n ih => have := startLt n; omega
def phase (n : ℕ) : ℕ := Nat.find (show ∃ k, n < start (k+1) from ⟨n,lt_of_le_of_lt (startBig n) (startLt n)⟩)
theorem phaseAt {k n : ℕ} (lo : start k ≤ n) (hi : n < start (k+1)) : phase n = k := by
  apply Nat.le_antisymm
  · unfold phase
    exact Nat.find_min' _ (m := k) hi
  by_contra h
  have hz : phase n + 1 ≤ k := by omega
  have hlt : n < start (phase n+1) := Nat.find_spec (p:=fun k => n < start (k+1)) _
  exact (not_lt.mpr (le_trans (startMono.monotone hz) lo)) hlt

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

theorem cumCongr (d : Dynamics B I J) (n : ℕ) (b : B) (p p' : Policy I J I) (q : Policy I J J)
    (same : ∀ h : List (I × J), h.length < n → p h = p' h) :
    cum d b p q n = cum d b p' q n := by
  induction n generalizing b p p' q with
  | zero => rfl
  | succ n ih =>
    have he := same [] (by simp)
    simp only [cum,he]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [ih (d.step b (i,j)) (shift p [(i,j)]) (shift p' [(i,j)]) (shift q [(i,j)])]
    intro h hl
    apply same
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

-- A conditional continuation bound at every public prefix remains a bound
-- after averaging over the entire prefix. This is the segment inequality
-- under *one arbitrary opponent*, not a new opponent chosen ex ante.
theorem prefixGuarantee (d : Dynamics B I J) (m l : ℕ) (b : B) (p : Policy I J I)
    (q : Policy I J J) (w : ℝ) (hc : ∀ h : List (I×J), h.length=m →
       w ≤ cum d (post d b h) (shift p h) (shift q h) l) :
    cum d b p q m + w ≤ cum d b p q (m+l) := by
  induction m generalizing b p q with
  | zero =>
    simpa [cum,post,shift] using hc [] rfl
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [cum]
    rw [← weights (p []) (q []) w,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro j _
    have more := ih (d.step b (i,j)) (shift p [(i,j)]) (shift q [(i,j)]) (by
      intro h hl
      have h1 := hc ((i,j)::h) (by simp [hl])
      simpa only [post,shiftAppend,List.singleton_append] using h1)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((p []).property.1 i) ((q []).property.1 j))
    linarith

def assemble (d : Dynamics B I J) (b : B) (choose : ℕ → B → Policy I J I) : Policy I J I :=
  fun h => let k := phase h.length
           choose (k+1) (post d b (h.take (start k))) (h.drop (start k))
theorem localRule (d : Dynamics B I J) (b : B) (choose : ℕ → B → Policy I J I)
    (k : ℕ) (h s : List (I × J)) (hh : h.length = start k) (hs : s.length < k+1) :
    shift (assemble d b choose) h s = choose (k+1) (post d b h) s := by
  have len : (h++s).length=h.length+s.length := List.length_append ..
  have eq : phase (h++s).length=k := phaseAt (by omega) (by rw [start];omega)
  simp only [shift,assemble,eq,←hh,List.take_left,List.drop_left]

theorem fullBlock (d : Dynamics B I J) (b : B) (choose : ℕ → B → Policy I J I)
    (q : Policy I J J) (k : ℕ) (w : ℝ)
    (lower : ∀ b' q', w ≤ cum d b' (choose (k+1) b') q' (k+1)) :
    cum d b (assemble d b choose) q (start k) + w ≤
    cum d b (assemble d b choose) q (start (k+1)) := by
  rw [start]
  apply prefixGuarantee
  intro h hh
  rw [cumCongr d (k+1) (post d b h) (shift (assemble d b choose) h)
      (choose (k+1) (post d b h)) (shift q h) (fun s hs => localRule d b choose k h s hh hs)]
  exact lower _ _

theorem nonnegative (d : Dynamics B I J) (hr : ∀ b a, 0 ≤ d.reward b a) (n : ℕ)
    (b : B) (p : Policy I J I) (q : Policy I J J) : 0 ≤ cum d b p q n := by
  induction n generalizing b p q with
  | zero => rfl
  | succ n ih =>
    apply Finset.sum_nonneg;intro i _
    apply Finset.sum_nonneg;intro j _
    exact mul_nonneg (mul_nonneg ((p []).property.1 _) ((q []).property.1 _))
        (add_nonneg (hr _ _) (ih _ _ _))
theorem cumMono (d : Dynamics B I J) (hr : ∀ b a, 0 ≤ d.reward b a)
    (b : B) (p : Policy I J I) (q : Policy I J J) : Monotone (cum d b p q) := by
  apply monotone_nat_of_le_succ; intro n
  simpa using prefixGuarantee d n 1 b p q 0
      (fun h _ => nonnegative d hr 1 (post d b h) (shift p h) (shift q h))
#print axioms fullBlock
#print axioms cumMono
end
end ClaudeBlocks538

