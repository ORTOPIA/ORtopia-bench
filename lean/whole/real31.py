"""Recheck objective ranges and arithmetic domains on the supplied predicates."""

from . import formula19


def drone(profile, rows, guards):
    # The first proof checks the arithmetic on the reference feasible set and
    # gives graph equality. The second recovers the SAME raw plan from any
    # submitted feasible choice using the identity observation; neither side
    # can use undefined arithmetic to attain a new solution.
    first = formula19.drone_feasible(profile, rows, guards).replace(
        "def whole :", "def forwardChecked :"
    )
    return first + r"""
def whole : Finding ((∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) ∧
    (∀ (p : Parameter) (d : Data) (x : Decision), (goldModel p).accepts d →
      ((goldModel p).feasible d x ∨ (userModel p).feasible d x) →
      """ + formula19.feasible_domain(guards) + r""")) := by
  classical
  cases forwardChecked with
  | equivalent h =>
    apply Finding.equivalent
    refine ⟨h.2, ?_⟩
    intro p d x hd hx
    apply h.1 p d x hd
    rcases hx with hx|hx
    · exact hx
    · obtain ⟨y, hy, same, _⟩ :=
        ((h.2 p).2 d hd x ((userModel p).value d x)).mpr ⟨x, hx, rfl, rfl⟩
      change y = x at same
      subst y
      exact hy
  | _ => exact .unknown
"""


def robot_cost(submitted):
    # Co-located parcels can share the same robot only when the submitted
    # exclusion does not test self-pairs. Both unit prices and fixed costs
    # are positive. The proof must bound every alternative number of trucks.
    return r"""
def robotDeliveryGap : Finding (∃ (p : Parameter) (d : Input p) (x : Plan p),
    (WholeReference.model p).accepts d ∧
    (WholeReference.model p).sense = .min ∧ (submitted p).sense = .min ∧
    (submitted p).feasible d x ∧ (submitted p).value d x = 8 ∧
    (∃ z, (WholeReference.model p).feasible d z) ∧
    (∀ y, (WholeReference.model p).feasible d y → 9 ≤ (WholeReference.model p).value d y)) := by
  classical
  first
  | ortopia_try 3500000 =>
    let q : Parameter := ⟨2,1,fun _ => 1⟩
    let a : Input q := ⟨fun _ => 0, fun _ => 1, fun _ => 1, 2, 2,
      fun i j => if i = j then 2 else 1, 1, 2, 2, 4, 1, 1, 1⟩
    let x : Plan q := ⟨fun _ => false, fun _ _ _ => true, fun _ _ => true, 1⟩
    let z : Plan q := ⟨fun _ => true, fun _ _ _ => false, fun _ _ => false, 1⟩
    apply Finding.equivalent
    refine ⟨q,a,x,trivial,rfl,rfl,?_,?_,⟨z,?_⟩,?_⟩
    · change actual_constraint q a x
      norm_num [actual_constraint, ROWS, q, a, x, nativeHome, Pilot.binary,
        WholeReference.bit, Fin.forall_fin_succ, Fin.sum_univ_succ]
    · change actual_objective q a x = 8
      norm_num [actual_objective, ROWS, q, a, x, WholeReference.bit, Fin.sum_univ_succ]
    · change WholeReference.feasible a z
      norm_num [WholeReference.feasible, q, a, z, WholeReference.bit,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
    · intro y hy
      change WholeReference.feasible a y at hy
      have h (i : Parcel q) : y.deliver i 0 0 = false := by
        have diag := hy.2.2.2.2.2.2 0 0 i i (by norm_num [a])
        cases e : y.deliver i 0 0
        · rfl
        · norm_num [e, WholeReference.bit] at diag
      have truck (i : Parcel q) : y.truck i = true := by
        have eq := hy.2.1 i
        change WholeReference.bit (y.truck i) +
          (∑ r : Fin 1, WholeReference.bit (y.deliver i 0 r)) = 1 at eq
        rw [Fin.sum_univ_one, h] at eq
        simpa [WholeReference.bit] using eq
      have pos : (1:ℝ) ≤ y.trucks := by exact_mod_cast hy.1
      change 9 ≤ WholeReference.cost a y
      cases e : y.enabled 0 0 <;>
        norm_num [WholeReference.cost, q, a, Fin.sum_univ_succ, truck, h, e, WholeReference.bit] <;>
        linarith
  | exact .unknown
#print axioms robotDeliveryGap
#reduce match robotDeliveryGap.status with | .equivalent => "robot-cost-gap" | _ => "robot-open"
""".replace("ROWS", ", ".join(submitted))
