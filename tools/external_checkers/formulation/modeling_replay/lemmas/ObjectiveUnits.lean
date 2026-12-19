import BusinessReformulation
import Mathlib

namespace BusinessReformulation
open ModelJudge
-- Example of a legitimate objective decoder. The submitted objective may be
-- maximum profit where the source reports minimum net cost, with a fixed
-- offset and a positive unit change (e.g., cents vs. dollars).
structure Units where
  perUnit : ℝ
  positive : 0 < perUnit
  offset : ℝ

noncomputable def asProfit (u:Units) (cost:ℝ) : ℝ := u.offset-u.perUnit*cost
noncomputable def asCost (u:Units) (profit:ℝ) : ℝ := (u.offset-profit)/u.perUnit

theorem restored (u:Units) (v:ℝ) : asCost u (asProfit u v)=v := by
  unfold asCost asProfit
  field_simp [ne_of_gt u.positive] <;> ring

theorem ranking (u:Units) (v w:ℝ) : asProfit u w ≤ asProfit u v ↔ v≤w := by
  unfold asProfit
  rw [sub_le_sub_iff_left, mul_le_mul_left u.positive]

theorem decodeGraph {P:Type} (u:Units) (ref:P→ℝ→Prop) (sub:P→ℝ→Prop)
    (maps:∀ p v,ref p v ↔ sub p (asProfit u v)) :
    ∀ p v,ref p v ↔ ∃ w,sub p w ∧ asCost u w=v := by
  intro p v
  constructor
  · exact fun h=>⟨asProfit u v,(maps p v).mp h,restored u v⟩
  · rintro ⟨w,h,rfl⟩
    apply (maps p _).mpr
    have e:asProfit u (asCost u w)=w := by
      unfold asProfit asCost;field_simp [ne_of_gt u.positive] <;> ring
    rwa [e]
#print axioms restored
#print axioms ranking
#print axioms decodeGraph
end BusinessReformulation
