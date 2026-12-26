"""Problem-specific proof search for the middle block of whole graphs.

Directions are independent. A map is only a search hint, never an axiom.
The second tactic compares existential images when a private lift cannot be
selected canonically. Names always come from this module and the trusted table.
"""
from whole import (graph_arithmetic, middle187_rules, middle187_special, middle187_dynamics,
                   middle187_prices, middle187_periods, middle187_risk)

# The number of public fields is unrelated to the dimensions of these maps.
# In particular incidence arrays can be partial (408), thresholds can be
# reindexed (431), and controls and state variables may be packed together.
_LIFTS = {
    "P0278": (None, "⟨x.1, x.2.2.2.2.2.2.1⟩"),
    "P0360": (None, None),
    "P0363": ("(x, fun _ _ => (0 : ℝ))", "x.1"),
    "P0364": (None, "x.1"),
    "P0408": ("(fun a => x.empty a.val.1 a.val.2, x.schedule)",
              "⟨fun i j => if h : i ≠ j then x.1 ⟨(i,j),h⟩ else 0, x.2⟩"),
    "P0412": (None, "x.1"),
    "P0431": ("(x.toPlan, Fin.cases x.etaOvertime x.eta, Fin.cases x.gammaOvertime x.gamma)",
              "⟨x.1,fun i => x.2.1 i.succ,fun i => x.2.2 i.succ,x.2.1 0,x.2.2 0⟩"),
    "P0435": ("((gold p).observe d x)", "x"),
    "P0436": ("((gold p).observe d x)", "x"),
    "P0439": (None, None),
    "P0440": (None, "((submitted p).observe d x)"),
    "P0444": (None, "x.1"),
    "P0445": (None, None),
    "P0447": (None, None),
    "P0449": (None, None),
    "P0452": (None, "x.1"),
    "P0454": (None, "⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1⟩"),
    "P0456": ("((gold p).observe d x,x.2)", "(x.1.alpha,x.2)"),
    "P0458": (None, "⟨x.1.toSubmission,x.2.1⟩"),
    "P0459": (None, "x.1"),
    "P0460": ("(x.choose,x.worth)", "⟨x.1,x.2⟩"),
    "P0461": (None, None),
    "P0462": (None, "x.1"),
    "P0463": (None, "x.1"),
    "P0465": (None, "x.1"),
    "P0466": (None, "⟨x.1,x.2.1⟩"),
    "P0467": ("(x.u,x.x)", "⟨x.1,x.2⟩"),
    "P0469": (None, "(x p d.revenue d.knownBound)"),
    "P0472": ("(x.contract,x.precision,WholeReference.criticalFractile d)", "⟨x.1,x.2.1⟩"),
    "P0474": ("(x,WholeReference.orderQuantile d * Real.sqrt (WholeReference.totalPrecision d))", "x.1"),
    "P0476": (None, None),
    "P0478": (None, "x.1"),
    "P0481": (None, "⟨x.1,x.2.1,x.2.2.1⟩"),
}


def _record(fields, permutation=None):
    # Coordinates in the submission follow the physical order, which need
    # not agree with the reference record constructor order.
    names = fields.split()
    order = permutation or list(range(len(names)))
    def idx(i):
        return "x" + ".2"*i + (".1" if i+1 < len(names) else "")
    return ("(" + ",".join("x."+names[i] for i in order) + ")",
            "⟨" + ",".join(idx(order.index(i)) for i in range(len(names))) + "⟩")


_LIFTS["P0470"] = _record(
    "toPlan payload energy truckTime droneTime ready serve early late returnLate before afterWindow retrieval",
    [0,1,2,4,3,6,5,12,10,11,7,8,9])
_LIFTS["P0479"] = _record("accel pos speed nominalHuman mean variance")
_LIFTS["P0477"] = (None, "⟨x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.2.1⟩")


def _source(pid, spec):
    ns, public, private, rules = spec
    defs = ["gold", "submitted", "WholeReference.model" if pid != "P0462" else "AllocationVariants.model"]
    if ns not in ("WholeReference", "AllocationVariants"):
        defs.append(ns + ".model")
    opening = ", ".join(defs + [ns + "." + n for n in public.split()])
    hidden = ", ".join(ns + "." + n for n in private.split())
    norm = ", ".join(rules.split() + ["and_assoc", "true_and", "and_true", "and_self",
                                     "exists_eq_left", "exists_eq_right", "Prod.mk.injEq"])
    common = "add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm, zero_add, add_zero, one_mul, mul_one"

    def expose(h):
        return ("ortopia_open " + h + " [" + hidden + "]") if hidden else "skip"

    def transfer(lift):
        if lift is None:
            # Keep all auxiliary variables existential. Skolemization is an
            # equivalence and no free optimization variable is set to zero.
            start = "rw [PlanGraph.Reachable]"
        else:
            start = "refine ⟨" + lift + ", ?_, ?_, ?_⟩"
        return f"""    · intro d hd x hx
      {start}
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 360000 =>
          simp only [{opening}, Prod.exists] at hx hd ⊢
          {expose("hx")}
          try simp only [{norm}, {common}] at hx ⊢
          all_goals
            have facts := And.intro hd hx
            solve
            | rfl
            | ortopia_from facts
            | (simp only [Classical.skolem, exists_and_left, exists_and_right, {norm}] at facts ⊢ <;> ortopia_from facts)
            | (intros; first | ring | linarith | omega)
            | (apply Finset.sum_congr rfl; intro i _; first | rfl | ring | (split <;> simp_all only [{norm}]))
"""
    fwd, rev = _LIFTS.get(pid, ("x", "x"))
    split = "cases d" if pid == "P0449" else "skip"
    return f"""  | ortopia_try 1300000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
{transfer(fwd)}{transfer(rev)}  | ortopia_try 680000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd plan val
    {split}
    all_goals
      simp only [PlanGraph.Reachable, {opening}, Prod.exists] at hd ⊢
      {expose("hd")}
      try simp only [{norm}, exists_and_left, exists_and_right, Classical.skolem, {common}]
      all_goals
        first
        | rfl
        | (constructor <;> intro h <;> have facts := And.intro hd h <;> ortopia_from facts)
        | (simp only [and_comm, and_left_comm, {norm}] <;> first | rfl | (constructor <;> intro h <;> ortopia_from h))
"""


def alternatives(pid):
    for ext in (middle187_special, middle187_dynamics, middle187_prices, middle187_periods, middle187_risk):
        imp, proof, tac = ext.alternatives(pid)
        if tac:
            return graph_arithmetic.IMPORTS + imp, proof, tac
    spec = middle187_rules.RULES.get(pid)
    if spec is None:
        return (), "", ""
    return graph_arithmetic.IMPORTS, "", _source(pid, spec)

