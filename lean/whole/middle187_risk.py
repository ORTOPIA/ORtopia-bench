"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0431 = (r"""
namespace TailRisk
open WholeReference
abbrev p : GParam := ⟨0,1,1⟩
def d : GInput p := ⟨fun _ => 1, 1, 1/2, 0, 2, fun _ => 1, fun _ _ _ => 1⟩
def x (k : ℝ) : (submitted p).Raw d := (⟨fun _ => 0,fun _ => 0⟩,fun _ => k,fun _ _ => 1)
theorem admitted : (gold p).accepts d := by
  norm_num [gold,WholeReference.model,accept,d,p,Fin.sum_univ_one]
theorem feasible (k : ℝ) (hk : k ≤ 0) : (submitted p).feasible d (x k) := by
  have small : k ≤ 1 := by linarith
  unfold x
  simp only [submitted]
  norm_num [d,p,Fin.sum_univ_one,Fin.forall_fin_succ,small]
theorem lower (y : (gold p).Raw d) (hy : (gold p).feasible d y) :
    0 ≤ (gold p).value d y := by
  have h := hy.2.2.2.2.2.2.2.1 0
  have h' := hy.2.2.2.2.2.2.2.2.2 0
  change WholeReference.Raw p at y
  simp only [gold,WholeReference.model,empirical] 
  norm_num [d,p,Fin.sum_univ_one] at h h' ⊢
  linarith
theorem cost (k : ℝ) : (submitted p).value d (x k) = 2*k+1 := by
  unfold x
  simp only [submitted]
  norm_num [d,p,Fin.sum_univ_one]
  <;> ring
theorem unbounded (b : ℝ) : ∃ z, (submitted p).feasible d z ∧ (submitted p).value d z < b := by
  let k := min 0 (b - 2)
  refine ⟨x k, feasible k (min_le_left _ _), ?_⟩
  rw [cost]
  have h0 : k ≤ 0 := min_le_left _ _
  have h1 : k ≤ b - 2 := min_le_right _ _
  linarith
end TailRisk
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.different
    intro h
    obtain ⟨z,hz,lt⟩ := TailRisk.unbounded 0
    refine PlanGraph.candOnly (a := gold TailRisk.p) (b := submitted TailRisk.p)
      TailRisk.d z TailRisk.admitted hz ?_ (h _)
    rintro ⟨y,hy,_,eq⟩
    exact (not_lt_of_ge (TailRisk.lower y hy)) (eq.trans_lt lt)
""")

_PROOFS = {
    "P0431": _P0431,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

