"""Countermodels to algebraic rewrites quantified over Pilot.Numbers.

The public type gives operations, not a commutative semiring. Instantiate it
only through its constructor and prove every extra law in the parameter.
These witnesses cannot distinguish the models over the reals.
"""
import re

from whole import solver_inputs


def _record(fields, values, zero):
    def term(f):
        value = values.get(f.name, "true" if f.result == "Bool" else zero)
        return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + value
    return "⟨" + ", ".join(map(term, fields)) + "⟩"


def _point(dims, data, decision):
    return (f"private abbrev param : GParam := ⟨ops,{dims}⟩\n"
            f"private def data : GInput param := {data}\n"
            f"private def decision : Contract.Decision param := {decision}\n")


def propose(contract, reference):
    """Select a small interpretation from the trusted signature and reference rows."""
    params = solver_inputs._fields(contract, "Parameter", "p")
    data = solver_inputs._fields(contract, "Data", "d")
    plan = solver_inputs._fields(contract, "Decision", "x")
    if (not params or params[0].result != "Pilot.Numbers" or not data or not plan
            or any(f.result not in {"p.num.R", "Bool"} or len(f.args) > 6 for f in data + plan)
            or any(f.result != "p.num.R" for f in plan)):
        return None
    expr = " ".join(reference.split())
    arity = [len(f.args) for f in plan]
    if all(f.result == "Nat" and not f.args for f in params[1:]) and len(params) <= 12:
        # A data coefficient times an observed vector entry. The nilpotent
        # coefficient kills the right factor, but not conversely.
        factor = re.search(r"sum p\.\w+ \(fun (\w+) => (d\.\w+) \1 \* (x\.\w+) \1\) = d\.", expr)
        if (factor and factor[3] == plan[0].name and arity[0] == 1
                and any(f.name == factor[2] and f.result == "p.num.R" for f in data)):
            inp = {factor[2]: "((0,1) : R)"}
            dec = {factor[3]: "o"}
            proof = _BALANCE
        # A mean times the sum of masked ones. Recover each component
        # of the public product, including the masked weight function.
        elif (arity == [2, 3, 2, 0] and re.search(
                re.escape(plan[2].name) + r" \w+ \w+ \* sum p\.\w+ \(fun \w+ => if .+? then 1 else 0\)", expr)):
            inp = {}
            dec = {plan[1].name: "o", plan[2].name: "((1,1) : R)"}
            proof = _MEAN.replace("@weight@", plan[1].name[2:])
        else:
            return None
        dims = ",".join(["1"] * (len(params) - 1))
        point = _point(dims, _record(data, inp, "z"), _record(plan, dec, "z"))
        return "matrix-product", _GOLD + _MATRIX + point + _REF_ONLY + proof + _END

    # Two active summands force a bound of two under addition. Capping
    # multiplication at one separates that sum from a scaled count.
    if (arity != [2, 1, 2] or len(params) != 6
            or any(f.result != "Nat" for f in params[1:4])
            or not params[4].result.endswith("a - b ≤ 0 ↔ a ≤ b")
            or not params[5].result.endswith("0 ≤ a - b ↔ b ≤ a")
            or not re.search(r"sum " + re.escape(params[3].name)
                             + r" \(fun _ => 1\) \* " + re.escape(plan[1].name) + r" \w+ - sum ", expr)):
        return None
    inputs = {f.name: ("false" if f.result == "Bool" else "(1:Int)" if len(f.args) == 2 else "(0:Int)")
              for f in data}
    decisions = {plan[1].name: "(1:Int)", plan[2].name: "(1:Int)"}
    point = _point("1,1,2,negDiff,posDiff", _record(data, inputs, "(0:Int)"),
                   _record(plan, decisions, "(0:Int)"))
    proof = _CAP_PROOF
    for tag, field in zip(("@select@", "@flag@", "@hit@"), plan):
        proof = proof.replace(tag, field.name[2:])
    return "saturated-product", _GOLD + _CAP + point + proof + _END


_GOLD = """def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  Contract.asModel p (Reference.model p)
"""
_MATRIX = """
-- Entrywise addition and order. Multiply the matrices [[a,b],[0,0]].
private abbrev R := Int × Int
private abbrev ops : Pilot.Numbers where
  R := R
  zero := ⟨(0,0)⟩
  one := ⟨(1,0)⟩
  add := ⟨fun x y => (x.1+y.1, x.2+y.2)⟩
  sub := ⟨fun x y => (x.1-y.1, x.2-y.2)⟩
  mul := ⟨fun x y => (x.1*y.1, x.1*y.2)⟩
  le := ⟨fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2⟩
  lt := ⟨fun x y => x.1 < y.1 ∧ x.2 < y.2⟩
private abbrev z : R := (0,0)
private abbrev o : R := (1,0)
"""
_CAP = """private abbrev ops : Pilot.Numbers :=
  { Pilot.integers with mul := ⟨fun (x y : Int) => min 1 (x*y)⟩ }
private theorem negDiff (a b : Int) : a - b ≤ 0 ↔ a ≤ b := by constructor <;> intro h <;> omega
private theorem posDiff (a b : Int) : 0 ≤ a - b ↔ b ≤ a := by constructor <;> intro h <;> omega
"""
_REF_ONLY = """def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 430000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold param) (b := submitted param)
      data decision ?_ ?_ ?_ (h param)
    · dsimp only [gold, Contract.asModel, Reference.model, data]
      repeat' first | apply And.intro | (intro) | refine ⟨0, ?_⟩ | trivial
    · dsimp only [gold, Contract.asModel, Reference.model, data, decision]
      repeat' first | apply And.intro | (intro) | rfl | decide | trivial
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, Contract.asModel, Reference.model, submitted, data, decision] at hp hy
      simp only [Prod.mk.injEq, if_true] at hp
"""
_BALANCE = """      have bad := hy.1
      rw [hp.1] at bad
      exact (by decide : ¬ (((0,1) : R) = (0,0))) bad
"""
_MEAN = """      have bad := hy.2.2.2.2.1 0 0
      have hw : y.@weight@ = fun _ _ _ => o := hp.2.1
      rw [hp.2.2, hw] at bad
      exact (by decide : ¬ (((1,1) : R) = (1,0))) bad
"""
_CAP_PROOF = """def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 430000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold param) (b := submitted param)
      data decision ?_ ?_ ?_ (h param)
    · dsimp only [gold, Contract.asModel, Reference.model, data, Pilot.binary]
      repeat' first | apply And.intro | (intro) | decide | (right; rfl)
    · dsimp only [submitted, Contract.asModel, data, decision, Pilot.binary]
      repeat' first | apply And.intro | (intro) | contradiction | rfl | decide | (left; rfl) | (right; rfl) | trivial
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, Contract.asModel, Reference.model, data] at hy
      have h0 := hy.2.1 0 0 rfl
      have h1 := hy.2.1 0 1 rfl
      have h2 := hy.2.2.2.1 0 rfl
      change (1:Int) ≤ y.@hit@ 0 0 + (0 + min 1 ((1-1)*y.@select@ 0 0)) at h0
      change (1:Int) ≤ y.@hit@ 0 1 + (0 + min 1 ((1-1)*y.@select@ 1 0)) at h1
      change (0:Int) ≤ min 1 ((0+1+1)*y.@flag@ 0) - (0+y.@hit@ 0 0+y.@hit@ 0 1) at h2
      simp only [Int.sub_self, Int.zero_mul, Int.zero_add, Int.add_zero] at h0 h1 h2
      omega
"""
_END = """
  | exact .unknown
end
#print axioms finding
#reduce finding.status

"""
