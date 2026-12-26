import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Reference (1)-(6), original transition, terminal, local, wellDefined,
qualify, whole, cover, total. All public data are FIXED.
Two customers 1,2. At each the independent demand equals 1 with mass 1.
Every directed edge costs 1, Q=1 and threshold F=1/2. Elementary routes:
01-0, 02-0 cost 2; 012-0, 021-0 cost 3. Both orders are explicitly retained.
Both manuscript completions use the same nonnegative remaining capacities.
The only variation is whether fractional deliveries are permitted.
We do not assume one of these completions in order to infer the other. -/
namespace R28Route
noncomputable section
abbrev Rule := ℝ → ℝ → Prop
def printed (q x : ℝ) := x ≤ min 1 q
def fractional (q x : ℝ) := 0 ≤ x ∧ printed q x
def integral (q x : ℝ) := (x = 0 ∨ x = 1) ∧ printed q x
def terminal (q : ℝ) := min q 1 / 1
def served (q x : ℝ) := min (x / 1) (terminal (q-x))
def maximumAt (X : Rule) (q x : ℝ) :=
  X q x ∧ ∀ z, X q z → served q z ≤ served q x
def allowed (X : Rule) :=
  ∀ q : ℝ, 0 ≤ q →
    (∀ x, X q x → printed q x ∧ 0 ≤ q-x) ∧ ∃ x, maximumAt X q x
-- Both domains admit an attained maximum at every nonnegative capacity.
-- Absolute integrability is immediate for the one-atom law.
theorem fractionalAllowed : allowed fractional := by
  intro q hq
  refine ⟨fun x hx => ⟨hx.2, sub_nonneg.mpr (le_min_iff.mp hx.2).2⟩,?_⟩
  by_cases h : q ≤ 2
  · refine ⟨q/2,⟨by linarith, le_min (by linarith) (by linarith)⟩,?_⟩
    intro z _
    simp only [served,terminal,div_one]
    have ub : min z (min (q-z) 1) ≤ q/2 := by
      have a := min_le_left z (min (q-z) 1)
      have b := le_trans (min_le_right z (min (q-z) 1)) (min_le_left _ _)
      linarith
    exact le_min ub (le_min (by linarith) (by linarith))
  · refine ⟨1,⟨by norm_num, le_min le_rfl (by linarith)⟩,?_⟩
    intro z _
    simp only [served,terminal,div_one]
    have b := le_trans (min_le_right z (min (q-z) 1)) (min_le_right _ _)
    exact le_min b (le_min (by linarith) b)

theorem integralAllowed : allowed integral := by
  intro q hq
  refine ⟨fun x hx => ⟨hx.2,sub_nonneg.mpr (le_min_iff.mp hx.2).2⟩,?_⟩
  have z : integral q 0 := ⟨Or.inl rfl,le_min zero_le_one hq⟩
  by_cases h : integral q 1
  · rcases le_total (served q 0) (served q 1) with a|a
    · refine ⟨1,h,?_⟩
      rintro x ⟨rfl|rfl,_⟩
      · exact a
      · exact le_rfl
    · refine ⟨0,z,?_⟩
      rintro x ⟨rfl|rfl,_⟩
      · exact le_rfl
      · exact a
  · refine ⟨0,z,?_⟩
    rintro x hx
    rcases hx.1 with rfl|rfl
    · exact le_rfl
    · exact (h hx).elim

-- At Q=1 the two-customer recursion reaches F exactly at x=1/2.
def pass (X : Rule) := ∃ x, maximumAt X 1 x ∧ 1/2 ≤ served 1 x
theorem onlyHalf (x : ℝ) : 1/2 ≤ served 1 x ↔ x = 1/2 := by
  simp only [served,terminal,div_one,le_min_iff]
  constructor
  · rintro ⟨a,b,c⟩
    linarith
  · intro e
    subst x
    norm_num

theorem routeTest (X : Rule) : pass X ↔ X 1 (1/2) := by
  constructor
  · rintro ⟨x,hx,v⟩
    rw [← (onlyHalf x).mp v]
    exact hx.1
  · intro h
    refine ⟨1/2,⟨h,?_⟩,(onlyHalf _).mpr rfl⟩
    intro z _
    have ub := (onlyHalf (1/2)).mpr rfl
    by_cases e : 1/2 ≤ served 1 z
    · rw [(onlyHalf z).mp e]
    · exact le_trans (le_of_not_ge e) ub

structure Cover where
  a : ℕ
  b : ℕ
  ab : ℕ
  ba : ℕ
def legal (X : Rule) (r : Cover) :=
  r.a ≤ 1 ∧ r.b ≤ 1 ∧ r.ab ≤ 1 ∧ r.ba ≤ 1 ∧
  r.a+r.ab+r.ba=1 ∧ r.b+r.ab+r.ba=1 ∧
  (0 < r.a ∨ 0 < r.b → 1/2 ≤ terminal 1) ∧
  (0 < r.ab ∨ 0 < r.ba → pass X)
def bill (r : Cover) := 2*r.a+2*r.b+3*r.ab+3*r.ba
def optimum (X : Rule) (n : ℕ) :=
  (∃ r, legal X r ∧ bill r=n) ∧ ∀ r, legal X r → n ≤ bill r

theorem sameCovers (X Y : Rule) :
    (∀ r, legal X r ↔ legal Y r) ↔ (X 1 (1/2) ↔ Y 1 (1/2)) := by
  constructor
  · intro h
    have e := h ⟨0,0,1,0⟩
    norm_num [legal,routeTest] at e
    exact e
  · intro h r
    simp only [legal,routeTest,h]

theorem optimum_cases (X : Rule) :
    (X 1 (1/2) → optimum X 3) ∧ (¬ X 1 (1/2) → optimum X 4) := by
  constructor
  · intro h
    refine ⟨⟨⟨0,0,1,0⟩,by norm_num [legal,bill,routeTest,h]⟩,?_⟩
    intro r hr
    rcases hr with ⟨a,b,c,d,e,f,_,_⟩
    unfold bill
    omega
  · intro h
    refine ⟨⟨⟨1,1,0,0⟩,by norm_num [legal,bill,terminal]⟩,?_⟩
    intro r hr
    rcases hr with ⟨a,b,c,d,e,f,_,u⟩
    have no : ¬(0 < r.ab ∨ 0 < r.ba) := fun k => h ((routeTest X).mp (u k))
    unfold bill
    omega

theorem separation :
    allowed fractional ∧ allowed integral ∧
    optimum printed 3 ∧ optimum fractional 3 ∧ optimum integral 4 ∧
    (∀ r, legal printed r ↔ legal fractional r) ∧
    ¬(∀ r, legal printed r ↔ legal integral r) := by
  have p : printed 1 (1/2) := by norm_num [printed]
  have f : fractional 1 (1/2) := by norm_num [fractional,printed]
  have i : ¬integral 1 (1/2) := by norm_num [integral]
  exact ⟨fractionalAllowed,integralAllowed,(optimum_cases _).1 p,
    (optimum_cases _).1 f,(optimum_cases _).2 i,
    (sameCovers _ _).mpr (iff_of_true p f),
    fun h => i (((sameCovers _ _).mp h).mp p)⟩

-- No common graph on the public input is identical to ALL allowed extensions.
theorem noUniqueGraph :
    ¬∃ G : Cover → Prop, ∀ X : Rule, allowed X → ∀ r, G r ↔ legal X r := by
  rintro ⟨G,h⟩
  have same : ∀ r, legal fractional r ↔ legal integral r :=
    fun r => (h fractional fractionalAllowed r).symm.trans (h integral integralAllowed r)
  have e := ((sameCovers fractional integral).mp same).mp
    (show fractional 1 (1/2) by norm_num [fractional,printed])
  norm_num [integral] at e
end
end R28Route
#print axioms R28Route.fractionalAllowed
#print axioms R28Route.integralAllowed
#print axioms R28Route.onlyHalf
#print axioms R28Route.routeTest
#print axioms R28Route.sameCovers
#print axioms R28Route.optimum_cases
#print axioms R28Route.separation
#print axioms R28Route.noUniqueGraph
