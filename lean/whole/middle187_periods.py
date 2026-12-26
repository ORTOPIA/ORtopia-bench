"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0215 = (r"""
namespace Shipping
open WholeReference
open scoped BigOperators
abbrev w : GParam := ⟨1,1,1,1,2,fun _ => 1,fun _ _ => 1⟩
def d : GInput w := {
  earliest := fun _ => 0
  latest := fun _ => 1
  qualityWeight := 1
  scheduleWeight := 1
  conversion := 1
  scheduleValue := fun _ _ => 1
  capacity := fun _ _ => 1
  upper := fun _ _ _ _ _ => 1
  lower := fun _ _ _ _ _ => 0
  penalty := fun _ => 1
  production := fun _ _ _ u => if u.val = 0 then 1 else 0
  composition := fun _ _ _ _ _ => 1 }
def x : GPlan w := ⟨fun _ _ => true, fun _ _ _ _ _ t u => if t.val = 1 ∧ u.val = 0 then 1 else 0⟩
theorem ok : (gold w).accepts d := by
  intro t
  change Fin 2 at t
  change (0:Fin 2) ≤ t ∧ t ≤ 1
  omega
theorem feasible : (gold w).feasible d x := by
  simp only [gold, WholeReference.model, WholeReference.feasible, arrivals, bit, x, d, w]
  simp [Fin.sum_univ_one, Fin.sum_univ_succ, Fin.forall_fin_succ]
end Shipping
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.refOnly (a := gold Shipping.w) (b := submitted Shipping.w) Shipping.d
      Shipping.x Shipping.ok Shipping.feasible ?_ (eqv _)
    rintro ⟨y,hy,hx,_⟩
    change y = Shipping.x at hx
    subst y
    have h := (hy.2.1 0 0 0 1 0 0 0).2
    norm_num [Shipping.x, Shipping.d, Shipping.w] at h
""")

_PROOFS = {
    "P0215": _P0215,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

