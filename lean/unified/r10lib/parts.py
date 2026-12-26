"""Factor the required theorem into independent implications for a pair of compiled models.
Every item is a proof object checked by the kernel. A failed search returns none.
"""

import re
from whole import transfer_extensions as tr
from whole.open_helpers import TACTIC
from .portfolio import deep


def values(k, work):
    defs = (work / "Submission.lean").read_text(encoding="utf8")
    m = re.search(r"(?m)^  Raw := fun d => (.*)", defs)
    pair = m and m[1].startswith("((GPlan p) ×")
    aliases = ["WholeReference.model"] if k != "P0462" else ["AllocationVariants.model"]
    _, helper, s = tr.alternatives(k)
    names = list(
        dict.fromkeys(
            t
            for t in re.findall(r"(?m)ortopia_open \w+ \[([^\]]*)\]", s)
            for t in t.replace(" ", "").split(",")
            if t and re.fullmatch(r"[a-zA-Z₁₂._0-9]+", t)
        )
    )
    ref = work / "WholeReference.lean"
    if ref.exists():
        for ns in re.findall(r"(?m)^private def (\w+)", ref.read_text(encoding="utf8")):
            if ns in [
                "rows",
                "decision",
                "feasible",
                "objective",
                "valid",
                "value",
                "validPlan",
                "cost",
                "reward",
                "bit",
                "ind",
                "binary",
                "selected",
            ]:
                names.append(ns)
    base = "gold,submitted," + ",".join(aliases)
    rows = "ge_iff_le, gt_iff_lt, ite_not, and_imp, forall_and, and_assoc, and_true, true_and, or_self, not_not, not_le, not_lt, eq_self_iff_true, div_one, one_mul,mul_one,sub_zero,add_zero,zero_add,neg_neg,zero_mul,mul_zero,Prod.mk.injEq, Nat.cast_one, Nat.cast_zero, pow_two, Finset.sum_filter"
    expanded = ", ".join(dict.fromkeys(names))

    def op(q):
        return f"try ortopia_open {q} [{expanded}]" if expanded else "skip"

    src = (
        TACTIC
        + deep()
        + """open scoped BigOperators
"""
    )
    tags = []

    def push(name, ty, tac):
        tags.append(name)
        return f"""
theorem {name} : {ty} := by
  ortopia_try 420000 =>
    {tac}
#print axioms {name}
"""

    valty = "∀ p, ∀ (d : GInput p), (gold p).accepts d → ∀ (x : (gold p).Raw d) (y : (submitted p).Raw d), (gold p).feasible d x → (submitted p).feasible d y → (gold p).observe d x = (submitted p).observe d y → (gold p).value d x = (submitted p).value d y"
    src += push(
        "commonValue",
        valty,
        f"""intro p d hd x y hx hy eq
    dsimp only [{base}] at eq ⊢
    try first | subst x | subst y | rw [eq] | rw [← eq]
    first
    | rfl
    | {op('hx')}
      try simp only [{rows},mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm,Finset.sum_add_distrib] 
      solve
      | rfl
      | (congr 12 <;> first | rfl | apply Subsingleton.elim)
      | ring""",
    )
    for a, b, key in [
        ("gold", "submitted", "forward"),
        ("submitted", "gold", "backward"),
    ]:
        plans = ["x", "(x.1)", "((" + a + " p).observe d x)"]
        if pair and b == "submitted":
            plans = [
                "(x,0)",
                "(x,fun _ => 0)",
                "(x,fun _ _ => 0)",
                "(x,fun _ _ => false)",
                "(x,fun _ => false)",
            ]
        target = f"∀ p, ∀ (d : GInput p), (gold p).accepts d → ∀ x : ({a} p).Raw d, ({a} p).feasible d x → ∃ y : ({b} p).Raw d, ({b} p).feasible d y ∧ ({b} p).observe d y = ({a} p).observe d x"
        src += push(
            key,
            target,
            f"""intro p d hd x hx
    first
"""
            + "".join(f"    | refine ⟨{plan},?_,rfl⟩\n" for plan in plans)
            + f"""    first
    | exact hx
    | dsimp only [{base}] at hx ⊢
      {op("hx")}
      try simp only [{rows}] at hx ⊢
      first
      | exact hx
      | match_rows hx
      | have facts := And.intro hd hx
        simp only [and_assoc, and_left_comm,and_comm,eq_comm,exists_and_left,exists_and_right,mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm] at facts ⊢
        match_rows facts""",
        )
    src += """
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    obtain ⟨y,hy,hp⟩ := forward p d hd x hx
    exact ⟨y,hy,hp,(commonValue p d hd x y hx hy hp.symm).symm⟩
  · intro d hd y hy
    obtain ⟨x,hx,hp⟩ := backward p d hd y hy
    exact ⟨x,hx,hp,commonValue p d hd x y hx hy hp⟩
end
#print axioms fullClaim
"""
    return src, tags + ["fullClaim"]
