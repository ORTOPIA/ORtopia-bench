import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
namespace Capacity
noncomputable section
open scoped BigOperators
variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J] [DecidableEq V]
structure Tree (V : Type*) [DecidableEq V] where
  root : V
  parent : V → V
  depth : V → ℕ
  earlier : ∀ n, n ≠ root → depth (parent n) < depth n
  path : V → Finset V
  rootPath : path root = {root}
  extendPath : ∀ n, n ≠ root → path n = insert n (path (parent n))
  fresh : ∀ n, n ≠ root → n ∉ path (parent n)

def stock (d : Tree V) (x : V → I → ℕ) (n : V) (i : I) : ℝ :=
  ∑ a ∈ d.path n, (x a i:ℝ)
def recRows (d : Tree V) (x : V → I → ℕ) (H : V → I → ℝ) : Prop :=
  (∀ i, H d.root i = x d.root i) ∧ ∀ n, n≠d.root → ∀ i, H n i=H (d.parent n) i+x n i
theorem stocks (d : Tree V) (x : V → I → ℕ) (H : V → I → ℝ) :
    recRows d x H ↔ H=stock d x := by
  have canonical : recRows d x (stock d x) := by
    constructor
    · intro i; simp [stock,d.rootPath]
    · intro n hn i; simp [stock,d.extendPath n hn,Finset.sum_insert,d.fresh n hn,add_comm]
  constructor
  · intro h
    funext n i
    suffices ∀ k n, d.depth n = k → H n i = stock d x n i from this _ n rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      by_cases e : n=d.root
      · subst n; exact (h.1 i).trans (canonical.1 i).symm
      · rw [h.2 n e,canonical.2 n e,ih _ (hn ▸ d.earlier n e) (d.parent n) rfl]
  · rintro rfl; exact canonical

def period (f : V → I → ℝ) (c : V → I → J → ℝ) (H : V → I → ℝ) (y : V → I → J → ℝ) (n:V) :=
  (∑ i, f n i * H n i) + ∑ i, ∑ j, c n i j*y n i j
theorem combine (f : V → I → ℝ) (c : V → I → J → ℝ) (H : V → I → ℝ) (y : V → I → J → ℝ) (n:V) :
   (∑ i, (f n i * H n i + ∑ j, c n i j * y n i j)) = period f c H y n := Finset.sum_add_distrib
theorem scaleCost (f : V → I → ℝ) (c : V → I → J → ℝ) (H : V → I → ℝ) (y : V → I → J → ℝ) (n:V) (w : ℝ) :
   (∑ i, (w*f n i) * H n i) + ∑ i, ∑ j, (w*c n i j) * y n i j = w*period f c H y n := by
   simp only [period,mul_add,Finset.mul_sum,mul_assoc]
theorem indicatorLookup {A : Type*} [Fintype A] [DecidableEq A] (key:A) (val:A → ℝ) :
    (∑ a, (if key=a then (1:ℝ) else 0)*val a) = val key := by
  simp [ite_mul,Finset.sum_ite_eq]
theorem incidenceSum (sel : Finset V) (v : V → ℝ) :
    (∑ a, (if a∈sel then (1:ℝ) else 0)*v a) = ∑ a∈sel, v a := by
  classical
  simp [ite_mul,← Finset.sum_filter]
def phys (d : Tree V) (dem : V → J → ℝ) (h : V → I → ℝ) (x : V → I → ℕ)
    (H : V → I → ℝ) (y : V → I → J → ℝ) (eta u : V → ℝ) (cost : V → ℝ) : Prop :=
  (∀ n i j, 0 ≤ y n i j) ∧ (∀ n j, ∑ i, y n i j = dem n j) ∧
  (∀ n i, ∑ j, y n i j ≤ h n i * H n i) ∧
  (∀ n, n≠d.root → 0≤u n ∧ cost n≤u n+eta (d.parent n))
theorem capacityDiv (H h v : ℝ) (pos : 0<h) : v/h≤H ↔ v≤h*H := by rw [div_le_iff pos,mul_comm]
def split (p w nextWeight risk eta u C : V → ℝ) :=
  (∑ n, p n*(w n*C n)) + (∑ n, p n*(nextWeight n*eta n)) + (∑ n, p n*(risk n*u n))
def joint (p w nextWeight risk eta u C : V → ℝ) :=
  ∑ n, p n*(w n*C n+nextWeight n*eta n+risk n*u n)
theorem sumCost (p w k r eta u C : V → ℝ) :
   split p w k r eta u C = joint p w k r eta u C := by
   simp only [split,joint,mul_add,Finset.sum_add_distrib]

-- The physical domain is shared. The costs and accumulated stocks are auxiliary
-- data in the recursively stated version and are uniquely recovered for each assessed policy.
theorem whole (d : Tree V) (dem : V → J → ℝ) (h f : V → I → ℝ) (c : V → I → J → ℝ)
    (p w k r : V → ℝ) (x : V → I → ℕ) (y : V → I → J → ℝ) (eta u : V → ℝ) (z : ℝ) :
    (phys d dem h x (stock d x) y eta u (period f c (stock d x) y) ∧
        z=joint p w k r eta u (period f c (stock d x) y)) ↔
    ∃ H C, recRows d x H ∧ (∀ n,C n=period f c H y n) ∧
        phys d dem h x H y eta u C ∧ z=split p w k r eta u C := by
  constructor
  · rintro ⟨he,hz⟩
    exact ⟨_,_,(stocks d _ _).mpr rfl,fun _ => rfl,he,hz.trans (sumCost p w k r eta u _).symm⟩
  · rintro ⟨H,C,hH,hC,hp,hz⟩
    obtain rfl := (stocks d _ _).mp hH
    have ec : C = period f c (stock d x) y := funext hC
    subst C
    exact ⟨hp,hz.trans (sumCost p w k r eta u _)⟩

theorem denseExtension (s : V → Prop) [DecidablePred s] (f : {n // s n} → ℝ) :
   ∃ dense : V → ℝ, ∀ n (h : s n), dense n = f ⟨n,h⟩ := by
   exact ⟨fun n => if h:s n then f ⟨n,h⟩ else 0,fun n h => dif_pos h⟩
#print axioms whole
#print axioms stocks
#print axioms combine
#print axioms scaleCost
#print axioms indicatorLookup
#print axioms incidenceSum
#print axioms capacityDiv
#print axioms sumCost
#print axioms denseExtension
theorem staged {K : Type*} [Fintype K] [DecidableEq K] (stage : V → K) (value : V → ℝ) :
    (∑ t, ∑ n, if stage n = t then value n else 0) = ∑ n, value n := by
  rw [Finset.sum_comm]
  simp
theorem relabel {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K]
    (key : A ≃ K) (i : K) (value : A → ℝ) :
    (∑ a, if key a = i then value a else 0) = value (key.symm i) := by
  classical
  have h : ∀ a, key a = i ↔ a=key.symm i := fun _ => key.apply_eq_iff_eq_symm_apply
  simp [h]
theorem padded {used : V → Prop} [DecidablePred used]
    (coefficient : V → ℝ) (unused : ∀ n, ¬used n → coefficient n=0)
    (v v' : V → ℝ) (hv : ∀ n, used n → v n=v' n) :
    (∑ n, coefficient n*v n) = ∑ n, coefficient n*v' n := by
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : used n
  · rw [hv n h]
  · simp [unused n h]
#print axioms staged
#print axioms relabel
#print axioms padded
end
end Capacity
