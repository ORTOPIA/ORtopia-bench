import Positive
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
open PlanGraph
noncomputable section
namespace Output503
set_option maxHeartbeats 3500000

/-- Only the finite file fields. No stochastic or value table hypothesis. -/
def fileData (d : Data503) :=
  6 ≤ d.L ∧ d.L ≤ 89 ∧ d.width 0 = 1 ∧ d.width d.L = 1 ∧
  (∀ k, k ≤ d.L → 0 < d.width k) ∧
  (∀ k j, k < d.L → j < d.width k → ∀ a,
    d.next k j a < d.width (k+1) ∧ (∑ s, d.m k j a s) = 32)

theorem ofFile {d : Data503} (h : fileData d) : valid503 d := by
  obtain ⟨hmin,hmax,hzero,hend,hpos,hs⟩ := h
  have hL : (6 : ℝ) ≤ d.L := by exact_mod_cast hmin
  have pos : (0:ℝ) < d.L := by linarith
  have hD : (0:ℝ) ≤ d.D := Nat.cast_nonneg _
  refine ⟨hmin,hmax,hzero,hend,hpos,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k j hk hj a
    obtain ⟨hn,hm⟩ := hs k j hk hj a
    refine ⟨hn,?_,hm,?_⟩
    · intro s
      rw [← hm]
      exact Finset.single_le_sum (f := d.m k j a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    · unfold probability503
      rw [← Finset.sum_div,← Nat.cast_sum,hm]
      norm_num
  · unfold T503; linarith
  · unfold T503; linarith
  · unfold T503; linarith
  · unfold T503; ring
  · unfold delta503; positivity
  · unfold delta503
    field_simp
    ring
  · unfold delta503
    have hdiv : 1/(8*(d.L:ℝ)) < 1 := (div_lt_iff (by positivity : 0 < 8*(d.L:ℝ))).mpr (by linarith)
    linarith

/-- Integer arithmetic with a single denominator for both choices at a stage. -/
def num (d : Data503) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,e => if e ≤ d.D then 1 else 0
  | n+1,k,j,e =>
    let c := fun a => ∑ s : Fin 4, d.m k j a s *
      num d n (k+1) (d.next k j a) (e+duration503 a s)
    max (c 0) (c 1)

def actionNum (d : Data503) (n k j e : ℕ) (a : Fin 2) :=
  ∑ s : Fin 4, d.m k j a s * num d n (k+1) (d.next k j a) (e+duration503 a s)

theorem scaled (d : Data503) (n k j e : ℕ) :
    (num d n k j e : ℚ) = Q503 d n k j e * 32^n := by
  induction n generalizing k j e with
  | zero => by_cases h : e ≤ d.D <;> simp [num,Q503,h]
  | succ n ih =>
    have step (a : Fin 2) :
        (actionNum d n k j e a : ℚ) =
        (∑ s : Fin 4, (d.m k j a s : ℚ)/32 *
          Q503 d n (k+1) (d.next k j a) (e + duration503 a s)) * 32^(n+1) := by
      unfold actionNum
      rw [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Nat.cast_mul,ih,pow_succ]
      ring
    change ((max (actionNum d n k j e 0) (actionNum d n k j e 1) : ℕ) : ℚ) = _
    rw [Nat.cast_max,step,step,← max_mul_of_nonneg _ _ (by positivity)]
    rfl

theorem choiceExact (d : Data503) (x : Coord503) (hx : x.k < d.L) (a : Fin 2) :
    chosen503 d (best503 d) x a ↔
    actionNum d (d.L-(x.k+1)) x.k x.j x.e a = num d (d.L-x.k) x.k x.j x.e := by
  let n := d.L - (x.k+1)
  have hn : d.L-x.k=n+1 := by dsimp only [n]; omega
  have step : (actionNum d n x.k x.j x.e a : ℝ) =
      eval503 d x.k x.j x.e a (best503 d (x.k+1)) * 32^(n+1) := by
    unfold actionNum eval503
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    have he := congrArg (fun q : ℚ => (q : ℝ))
      (scaled d n (x.k+1) (d.next x.k x.j a) (x.e+duration503 a s))
    push_cast at he
    rw [Nat.cast_mul,he,pow_succ]
    unfold probability503 best503
    dsimp only [n]
    ring
  have hv : (num d (d.L-x.k) x.k x.j x.e : ℝ) =
      best503 d x.k x.j x.e * 32^(n+1) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (scaled d (d.L-x.k) x.k x.j x.e)
    push_cast at h
    rw [h]
    unfold best503
    rw [hn]
  have hpos : (0 : ℝ) < 32^(n+1) := by positivity
  unfold chosen503
  rw [← mul_left_inj' hpos.ne',← step,← hv]
  exact Nat.cast_inj

/-- The report uses the exact reduced rational probability and only decisions on
    reachable, nontrivial states. No tie-breaking on unreported states is observed. -/
def report (d : Data503) (q : Public503) (z : ℚ) :=
  Reachable (layered503 false true) d q (z:ℝ)
def manuscript (d : Data503) (q : Public503) (z : ℚ) :=
  Reachable (withBoundary503 true) d q (z:ℝ)

theorem tenReports (d : Fin 10 → Data503) (hd : ∀ i, fileData (d i)) :
    (∀ (q : Fin 10 → Public503) (z : Fin 10 → ℚ), (∀ i, report (d i) (q i) (z i)) ↔ (∀ i, manuscript (d i) (q i) (z i))) ∧
    ∀ i z, (∃ q, manuscript (d i) q z) ↔
      z = (num (d i) (d i).L 0 0 0 : ℚ) / 32^(d i).L := by
  constructor
  · intro q z
    exact forall_congr' fun i => (graph503 false true (Or.inr rfl)).2 _ (ofFile (hd i)) _ _
  · intro i z
    have h := (objectiveImage503 (ofFile (hd i)) false true (z:ℝ)).2
    unfold manuscript
    rw [h,scaled, mul_div_cancel_right₀ _ (by positivity)]
    simp [best503]
end Output503
end
#print axioms Output503.ofFile
#print axioms Output503.scaled
#print axioms Output503.choiceExact
#print axioms Output503.tenReports
