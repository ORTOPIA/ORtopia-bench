import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

namespace BlindGame
open scoped BigOperators
noncomputable section
abbrev PosN := {n : ℕ // 0<n}
abbrev Err := {e : ℝ // 0<e}
abbrev Small := {e : ℝ // 0<e ∧ e<1}
variable {B S T : Type*}
abbrev Pay (B S T : Type*) := B → ℕ → S → T → ℝ
structure Witness (S T : Type*) where
  s : S
  t : T
  cutoff : PosN
def Good (g : Pay B S T) (b : B) (z e : ℝ) (w : Witness S T) :=
  ∀ n : ℕ, w.cutoff.val ≤ n →
    (∀ t, z-e ≤ g b n w.s t) ∧ (∀ s, g b n s w.t ≤ z+e)
def Uniform (g : Pay B S T) (b : B) (z : ℝ) :=
  ∀ e : Err, ∃ w, Good g b z e.val w
theorem mono {g : Pay B S T} {b : B} {z e f : ℝ} {w} (h : Good g b z e w) (he : e≤f) :
    Good g b z f w := by
  intro n hn
  exact ⟨fun t => by have := (h n hn).1 t; linarith, fun s => by have := (h n hn).2 s; linarith⟩
theorem unique {g : Pay B S T} {b : B} {x y : ℝ} (hx : Uniform g b x) (hy : Uniform g b y) : x=y := by
  have one : ∀ {x y : ℝ}, Uniform g b x → Uniform g b y → x≤y := by
    intro x y hx hy
    by_contra bad
    have e : 0 < (x-y)/3 := by have := lt_of_not_ge bad; linarith
    obtain ⟨w,hw⟩ := hx ⟨_,e⟩
    obtain ⟨v,hv⟩ := hy ⟨_,e⟩
    have lo := (hw (max w.cutoff.val v.cutoff.val) (le_max_left _ _)).1 v.t
    have hi := (hv (max w.cutoff.val v.cutoff.val) (le_max_right _ _)).2 w.s
    change x-(x-y)/3 ≤ _ at lo
    change _ ≤ y+(x-y)/3 at hi
    linarith
  exact le_antisymm (one hx hy) (one hy hx)
theorem allBeliefs (g : Pay B S T) (v : B → ℝ) :
    (∀ b, Uniform g b (v b)) ↔ ∃ witness : B → Err → Witness S T,
      ∀ b e, Good g b (v b) e.val (witness b e) := by
  constructor
  · intro h
    exact ⟨fun b e => Classical.choose (h b e),fun b e => Classical.choose_spec (h b e)⟩
  · rintro ⟨w,hw⟩ b e
    exact ⟨_,hw b e⟩
theorem precision (g : Pay B S T) (b : B) (z : ℝ) :
    Uniform g b z ↔ ∃ w : PosN → Witness S T, ∀ q, Good g b z (1/(q.val:ℝ)) (w q) := by
  constructor
  · intro h
    have hh : ∀ q : PosN, ∃ w, Good g b z (1/(q.val:ℝ)) w :=
      fun q => h ⟨_,one_div_pos.mpr (Nat.cast_pos.mpr q.property)⟩
    exact ⟨fun q => Classical.choose (hh q),fun q => Classical.choose_spec (hh q)⟩
  · rintro ⟨w,hw⟩ e
    obtain ⟨q,hq⟩ := exists_nat_one_div_lt e.property
    let j : PosN := ⟨q+1,Nat.succ_pos _⟩
    exact ⟨w j,mono (hw j) (by simpa [j] using le_of_lt hq)⟩
theorem smallPrecision (g : Pay B S T) (b : B) (z : ℝ) :
    Uniform g b z ↔ ∃ w : Small → Witness S T, ∀ e, Good g b z e.val (w e) := by
  constructor
  · intro h
    have hh : ∀ q : Small, ∃ w, Good g b z q.val w := fun q => h ⟨_,q.property.1⟩
    exact ⟨fun q => Classical.choose (hh q), fun q => Classical.choose_spec (hh q)⟩
  · rintro ⟨w,hw⟩ e
    let j : Small := ⟨min e.val (1/2),lt_min e.property (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    exact ⟨w j,mono (hw j) (min_le_left _ _)⟩

-- The reference explicitly grants existence and independence of the initial belief on the
-- admissible (uniformly ergodic) inputs. Its convergence clause is retained as a parameter
-- of this logical elimination rule; nothing about arbitrary nonergodic games is assumed.
theorem referenceProjection (g : Pay B S T) (v : B → ℝ) (base : B)
    (original : ∀ b, Uniform g b (v b)) (constant : ∀ b, v b = v base) (z : ℝ) :
    (∀ b, Uniform g b z) ↔ z=v base := by
  constructor
  · exact fun h => unique (h base) (original base)
  · rintro rfl b
    rw [← constant b]; exact original b
theorem atBelief (g : Pay B S T) (v : B → ℝ) (b : B) (original : Uniform g b (v b)) (z : ℝ) :
    Uniform g b z ↔ z=v b := ⟨fun h => unique h original,fun h => h.symm ▸ original⟩

abbrev Simplex (A : Type*) [Fintype A] := {p : A → ℝ // (∀ a, 0≤p a) ∧ (∑ a, p a)=1}
theorem convergence {g : Pay B S T} (b : B) (z : ℝ) (vN : ℕ → ℝ)
    (lower : ∀ n (s : S) a, (∀ t, a ≤ g b n s t) → a ≤ vN n)
    (upper : ∀ n (t : T) a, (∀ s, g b n s t ≤ a) → vN n ≤ a)
    (uniform : Uniform g b z) :
    ∀ e : Err, ∃ K : PosN, ∀ n ≥ K.val, |vN n-z| < e.val := by
  intro e
  have hhalf : 0 < e.val/2 := half_pos e.property
  obtain ⟨w,hw⟩ := uniform ⟨_,hhalf⟩
  refine ⟨w.cutoff, ?_⟩
  intro n hn
  have lo := lower n w.s _ (hw n hn).1
  have hi := upper n w.t _ (hw n hn).2
  change z-e.val/2 ≤ _ at lo
  change _ ≤ z+e.val/2 at hi
  have he := e.property
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
#print axioms convergence
abbrev Tagged (A : Type*) := Σ n : ℕ, Fin n → A
abbrev Policy (A I : Type*) [Fintype I] := Tagged A → Simplex I
def curryPolicy {A I : Type*} [Fintype I] :
    Policy A I ≃ ((n : ℕ) → (Fin n → A) → Simplex I) where
  toFun p n h := p ⟨n,h⟩
  invFun p h := p h.1 h.2
  left_inv _ := rfl
  right_inv _ := rfl
theorem factorLast {K : Type*} [Fintype K] (priorMass : ℝ) (row : Simplex K) :
    (∑ k, priorMass*row.val k) = priorMass := by rw [← Finset.mul_sum,row.property.2,mul_one]
theorem commonWeights {A : Type*} [Fintype A] (b : ℝ) (actions transitions : A → ℝ) :
    b * (∏ m, actions m * transitions m) = b * (∏ m, actions m) * (∏ m,transitions m) := by
  rw [Finset.prod_mul_distrib,mul_assoc]
theorem rewards {A H : Type*} [Fintype A] [Fintype H] (mass : A → ℝ) (reward : H → A → ℝ) (n : ℝ) :
    (∑ a, mass a * ((1/n) * ∑ h, reward h a)) =
    (1/n)*∑ h, ∑ a, mass a*reward h a := by
  calc
    _ = ∑ a, (1/n)*∑ h, mass a*reward h a := by
      apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]; ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
#print axioms unique
#print axioms allBeliefs
#print axioms precision
#print axioms smallPrecision
#print axioms referenceProjection
#print axioms atBelief
#print axioms factorLast
#print axioms commonWeights
#print axioms rewards
theorem curryRoundtrip {A I : Type*} [Fintype I] (p : Policy A I) :
    curryPolicy.symm (curryPolicy p) = p := curryPolicy.symm_apply_apply p
#print axioms curryRoundtrip
end
end BlindGame
