"""Project strict graph counterexamples onto specific public quantities.

The second proof only sees the selected coordinate or invariant. A proof about
a null event or an auxiliary field is retained as a pointwise diagnostic.
"""

# Predicates here are applied to *observations*, not private raw decisions.
# Each application must be checked on both live models by Lean.
TESTS = {
    "P0047": ("reference", "disconnected-cycle", "d", "admitted",
        """fun a => a.takes (c 1 false) (c 2 false) 0 = true ∧
      a.takes (c 2 false) (c 1 false) 0 = true""",
        """refine ⟨⟨x,deliveredPlan,rfl,rfl⟩, ?_⟩
  rintro ⟨y,hy,ab,ba⟩
  have step : ∃ f : node → K p → ℝ, ∀ k i, (f i k ≥ 0 ∧ f i k ≤ (2*(p.requests:ℝ)+4)-1) ∧
      ∀ j, d.arc i j = true → f j k ≥ f i k + 1 -
      (2*(p.requests:ℝ)+4)*(1-(if d.arc i j = true ∧
        ((submitted p).observe d y).takes i j k = true then 1 else 0)) := by
    first | exact hy.1 | ortopia_from hy
  obtain ⟨f,h⟩ := step
  have a := (h 0 (c 1 false)).2 (c 2 false) (by decide)
  have b := (h 0 (c 2 false)).2 (c 1 false) (by decide)
  rw [if_pos ⟨by decide,ab⟩] at a
  rw [if_pos ⟨by decide,ba⟩] at b
  linarith"""),
    "P0081": ("reference", "service-without-a-final-stop", "d", "admitted",
        """fun a => (∀ j, a.last 0 j = false) ∧ (∀ e, a.between 0 e = true)""",
        """refine ⟨⟨x,offered,fun _ => rfl,fun _ => rfl⟩, ?_⟩
  rintro ⟨y,hy,hl,hb⟩
  let u := (submitted par).observe d y
  have law : ∀ k : K par, ∀ S : R par → Prop, ∀ i : R par, S i →
      (∑ j, if S j then (if u.last k j then (1:ℝ) else 0) else 0) +
        (∑ a : Pair par, if S a.val.1 ∧ ¬ S a.val.2 then (if u.between k a then (1:ℝ) else 0) else 0)
          ≥ (if u.last k i then (1:ℝ) else 0) +
            (∑ a : Pair par, if a.val.1=i then (if u.between k a then (1:ℝ) else 0) else 0) := by
    first | exact hy.2.2.2.2.1 | ortopia_from hy
  have bad := law 0 (fun _ => True) 0 trivial
  norm_num [u,hl,hb,send] at bad"""),
    "P0104": ("reference", "offline-active-power", "d", "admitted",
        "fun a => a.active 0 none ≠ 0",
        """refine ⟨⟨x,offered,by change (1:ℝ) ≠ 0; norm_num⟩, ?_⟩
  rintro ⟨y,hy,ne⟩
  let u := (submitted par).observe d y
  have rule : ∀ g k, ¬ d.generatorOnline g k = true → u.active g k = 0 ∧ u.reactive g k = 0 := by
    first | exact hy.2.2.2.1 | ortopia_from hy
  exact ne (rule 0 none (by decide)).1"""),
    "P0165": ("submission", "ineligible-investment", "d", "admitted",
        "fun a => a.build (.inr 0) = true",
        """obtain ⟨y,hy,eq⟩ := offered
  refine ⟨⟨y,hy,?_⟩,?_⟩
  · change ((submitted par).observe d y).build (.inr 0) = true
    rw [eq]
    rfl
  · rintro ⟨x,hx,h⟩
    exact Bool.false_ne_true ((hx.1 (.inr 0) rfl).symm.trans h)"""),
    "P0455": ("submission", "price-outside-support", "d", "admitted",
        "fun a => a.price (3:Fin 4) < 0",
        """refine ⟨⟨price,offered,?_⟩,?_⟩
  · change (-1:ℝ) < 0
    norm_num
  · rintro ⟨x,hx,h⟩
    exact (not_lt_of_ge (hx.2.1 _)) h"""),
    "P0059": ("submission", "zero-time-probability-mass", "d", "admitted",
        """fun a => let w : Path par := fun _ => ((0,(0,true)),0)
      (∑' b, a.probability 0 (fun i => w i.val) (w 0).1 b) ≠ 1""",
        """refine ⟨⟨idle,offered,?_⟩,?_⟩
  · simp [submitted,idle,running]
  · rintro ⟨y,hy,h⟩
    exact h (hy.2.2.1 0 (fun _ => ((0,(0,true)),0))).2.2"""),
}


def extend(pid):
    side, scope, data, legal, predicate, proof = TESTS[pid]
    a, b = "WholeReference.model par", "submitted par"
    if side == "submission":
        a, b = b, a
    return f"""
noncomputable section
namespace Trial{pid}
open WholeReference Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
def publicTest : GPlan par → Prop := {predicate}
theorem observableGap :
    (WholeReference.model par).accepts {data} ∧
    (∃ x, ({a}).feasible {data} x ∧ publicTest (({a}).observe {data} x)) ∧
    ¬∃ y, ({b}).feasible {data} y ∧ publicTest (({b}).observe {data} y) := by
  refine ⟨{legal}, ?_⟩
  unfold publicTest
  {proof}
end Trial{pid}
end
#print axioms Trial{pid}.observableGap
"""


def check_ready(pid, work, compiler, interface):
    if pid not in TESTS or interface[0] != "WholeReference" or list(interface[-1]) != ["fixed"]:
        return None
    from . import separate30

    return separate30.check_ready(pid, work, compiler, projection=extend(pid))
