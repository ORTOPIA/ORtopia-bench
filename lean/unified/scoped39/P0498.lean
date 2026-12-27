/- Compare conditional expected receipts for a full post-exploration
   decision on every tape. This is not a bound on the best private
   policy, which may choose a different continuation. -/
namespace Scope39
open Offer PrivateScalarPricing
theorem valid (p : GParam) (d : GInput p) :
    (WholeReference.model p).accepts d ∧
      (submitted p).feasible d (witness d) ∧
      ∀ x, (WholeReference.model p).feasible d x →
        ∀ (k : Fin 128) (t : T p), p.explore ≤ t.val →
          (((submitted p).observe d (witness d)) k).price t *
            logistic (feature d t * d.theta) <
          (((WholeReference.model p).observe d x) k).price t *
            logistic (feature d t * d.theta) := by
  refine ⟨trivial,allowed d,?_⟩
  intro x hx k t ht
  change (output d k).price t * _ < (x k).price t * _
  rw [(hx k t).2.1]
  simp only [output,if_neg (not_lt.mpr ht),zero_mul,one_mul]
  unfold logistic
  positivity
end Scope39
#print axioms Scope39.valid
