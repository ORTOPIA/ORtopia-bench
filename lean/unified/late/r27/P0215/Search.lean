import Mathlib
noncomputable section
namespace P0215Audit

/-
One mine, one port, one product, one attribute. Both schedules have value 0,
grade 3. The early schedule produces (1,0), the late schedule produces (0,1).
T_R = fee = beta1 = beta2 = 1. f(t) = g(t) = t. Each period has capacity 1.
Thus the selected production at t must ship in full at t. The other schedule
ships 0 by its own mineBalance. Single-port capacity holds in both cases.
-/
def feasible (early : Bool) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
  x = (if early then 1 else 0) ∧ y = (if early then 0 else 1)
def penalty (l u x : ℝ) : ℝ :=
  max 0 (x * 3 - u * x) + max 0 (l * x - x * 3)
-- reference.tex 34-47 allows a different U in each period.
def refCost (x y : ℝ) := penalty 0 2 x + penalty 0 3 y
-- original.json upper,lower axes [P,L,N,Q], with no T.
def subCost (l u x y : ℝ) := penalty l u x + penalty l u y
def best (c : ℝ → ℝ → ℝ) (e : Bool) (x y : ℝ) : Prop :=
  feasible e x y ∧ ∀ b a d, feasible b a d → c x y ≤ c a d

theorem changedOptimum :
    best refCost false 0 1 ∧ ¬best refCost true 1 0 ∧
    ∀ l u, best (subCost l u) true 1 0 ∧ best (subCost l u) false 0 1 := by
  have h1 : feasible true 1 0 := by norm_num [feasible]
  have h2 : feasible false 0 1 := by norm_num [feasible]
  have h3 : refCost 0 1 < refCost 1 0 := by norm_num [refCost,penalty,max_def]
  refine ⟨⟨h2, ?_⟩, fun h => (not_le.mpr h3) (h.2 false 0 1 h2), ?_⟩
  · rintro b a d ⟨_,_,_,_,rfl,rfl⟩
    cases b
    · exact le_rfl
    · exact h3.le
  · intro l u
    refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩ <;>
      rintro b a d ⟨_,_,_,_,rfl,rfl⟩ <;>
      cases b <;> simp [subCost, add_comm]

/- Nonzero schedules with strict opposite rankings.
   The same singleton sets and identity windows as above. Capacity (6,6),
   grades (3,3) under either schedule. A has output (4,1), value 2.
   B has output (1,4), value 1. Bounds (1,2) then (1,4). All weights = 1.
   a,b are the two onePlan selectors. x,y are the total loads in periods
   1 and 2; with identity windows each individual shipment is fixed by
   mineBalance to selected output. -/
def feasible2 (a b x y : ℝ) : Prop :=
  (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ a + b = 1 ∧
  x = a * 4 + b * 1 ∧ y = a * 1 + b * 4 ∧ 0 ≤ x ∧ x ≤ 6 ∧ 0 ≤ y ∧ y ≤ 6

def bill (l₁ u₁ l₂ u₂ a b x y : ℝ) :=
  (penalty l₁ u₁ x - (a * 2 + b * 1)) + (penalty l₂ u₂ y - (a * 2 + b * 1))

def opt2 (c : ℝ → ℝ → ℝ → ℝ → ℝ) (a b x y : ℝ) : Prop :=
  feasible2 a b x y ∧ ∀ i j m n, feasible2 i j m n → c a b x y ≤ c i j m n

theorem reversedOptimum :
    opt2 (bill 1 2 1 4) 0 1 1 4 ∧ ¬ opt2 (bill 1 2 1 4) 1 0 4 1 ∧
    ∀ l u, opt2 (bill l u l u) 1 0 4 1 ∧ ¬ opt2 (bill l u l u) 0 1 1 4 := by
  have ha : feasible2 1 0 4 1 := by norm_num [feasible2]
  have hb : feasible2 0 1 1 4 := by norm_num [feasible2]
  have h : bill 1 2 1 4 0 1 1 4 < bill 1 2 1 4 1 0 4 1 := by
    norm_num [bill,penalty,max_def]
  have only : ∀ i j m n, feasible2 i j m n →
      (i=1 ∧ j=0 ∧ m=4 ∧ n=1) ∨ (i=0 ∧ j=1 ∧ m=1 ∧ n=4) := by
    rintro i j m n ⟨hi,hj,hs,hx,hy,_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> subst m <;> subst n <;>
      norm_num at hs ⊢
  refine ⟨⟨hb, ?_⟩, fun hc => not_le.mpr h (hc.2 0 1 1 4 hb), ?_⟩
  · intro i j m n hf
    rcases only i j m n hf with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact h.le
    · exact le_rfl
  · intro l u
    have h' : bill l u l u 1 0 4 1 < bill l u l u 0 1 1 4 := by
      unfold bill
      linarith
    refine ⟨⟨ha, ?_⟩, fun hc => not_le.mpr h' (hc.2 1 0 4 1 ha)⟩
    intro i j m n hf
    rcases only i j m n hf with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact le_rfl
    · exact h'.le

end P0215Audit
#print axioms P0215Audit.changedOptimum
#print axioms P0215Audit.reversedOptimum
