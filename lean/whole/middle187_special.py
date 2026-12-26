"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0213 = (r"""

""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    have ab : ∀ (d : GInput p) (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x := by
      intro d x
      simp only [gold, submitted, WholeReference.model, WholeReference.feasible, WholeReference.signedSquare,
        pow_two, ne_eq, ite_not]
      constructor
      · rintro ⟨pressure,low,eq,flow,pipes,resist⟩
        refine ⟨⟨fun i => ⟨pressure i,low i⟩,flow⟩,?_,pipes,resist⟩
        intro i
        have h := low i
        rw [eq i]
        split <;> rename_i hkind
        · simpa only [if_pos hkind] using h
        · rfl
      · rintro ⟨⟨nodes,flow⟩,eq,pipes,resist⟩
        refine ⟨fun i => (nodes i).1,fun i => (nodes i).2,?_,flow,pipes,resist⟩
        intro i
        have h := (nodes i).2
        rw [eq i]
        split <;> rename_i hkind
        · exact (show x.nomination i = 0 by simpa only [if_pos hkind] using h).symm
        · rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(ab d x).mp h,rfl,rfl⟩
    · exact fun d _ x h => ⟨x,(ab d x).mpr h,rfl,rfl⟩
""")

_P0450 = (r"""
namespace Opportunity
theorem split (a b c d f : ℝ) :
    f ≤ a - b + (c - d) ↔ f + b + d ≤ a + c := by
  constructor <;> intro h <;> linarith
end Opportunity
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      intro t stock cap S allowed
      have h := hx t stock S cap allowed
      rw [ge_iff_le, Finset.sum_sub_distrib, Opportunity.split] at h
      exact h
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      intro t stock S cap allowed
      rw [ge_iff_le, Finset.sum_sub_distrib, Opportunity.split]
      exact hx t stock cap S allowed
""")

_P0473 = (r"""
namespace Market
def mu (p : ℝ) := 8 - 2 * (p - 41 / 8)
def inside (p q : ℝ) := mu p - ((1-(q - mu p))*(1-(q - mu p)))/4
def sale (p q : ℝ) :=
  if q - mu p ≤ -1 then q else if q - mu p ≥ 1 then mu p else inside p q
theorem quad (p q : ℝ) (hp : 3 ≤ p) : p * inside p q - 3*q ≤ 69/4 := by
  have h1 := mul_nonneg (sq_nonneg (p - 6)) (show 0 ≤ 2*p - 1/4 by linarith)
  have h2 := sq_nonneg (p*(mu p+1-q)-6)
  apply le_of_mul_le_mul_left _ (show 0 < p by linarith)
  unfold inside mu
  unfold mu at h2
  nlinarith only [h1,h2]
theorem best (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * sale p q - 3*q ≤ 69/4 := by
  by_cases low : p ≤ 3
  · have hs : sale p q ≤ q := by
      unfold sale
      split
      · exact le_rfl
      · split
        · linarith
        · unfold inside
          nlinarith [sq_nonneg (q-mu p+1)]
    linarith [mul_le_mul_of_nonneg_left hs hp, mul_le_mul_of_nonneg_right low hq]
  have large := le_of_not_ge low
  unfold sale
  split
  · next h =>
    have he := quad p (mu p - 1) large
    unfold inside at he
    nlinarith [mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ mu p - 1 - q by linarith)]
  · split
    · next h =>
      have he := quad p (mu p + 1) large
      unfold inside at he
      nlinarith
    · exact quad p q large
end Market
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.different
    intro he
    refine PlanGraph.candOnly (a := gold ()) (b := submitted ()) ()
      (41/8, 6, 25/4) trivial ?_ ?_ (he ())
    · refine ⟨?_,?_,?_⟩
      · norm_num
      · rintro p q ⟨a,b,_⟩
        change p * Market.sale p q - 3*q ≤ 6 * Market.sale 6 (25/4) - 3*(25/4)
        refine (Market.best p q a b).trans ?_
        norm_num [Market.sale,Market.inside,Market.mu]
      · change 3 ≤ Market.sale 6 (25/4)
        norm_num [Market.sale,Market.inside,Market.mu]
    · rintro ⟨y,_,hy,hv⟩
      change y = ⟨41/8, 6, Market.sale 6 (25/4)⟩ at hy
      subst y
      simp only [gold,WholeReference.model,submitted] at hv
      ortopia_open hv [sales]
      norm_num [Market.sale, Market.inside, Market.mu] at hv
""")

_PROOFS = {
    "P0213": _P0213,
    "P0450": _P0450,
    "P0473": _P0473,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

