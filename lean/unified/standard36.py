"""Derive the live decision graph from the actual mathematical operators.

Two audited goals per family: first, a result for *any* implementation of the
operator laws. Second, discharge those laws on the standard model's data.
No decisions or objective values from the template are used as submissions.
The original polymorphic interface can have countermodels with arbitrary
operators, so neither theorem replaces its graph verdict.
"""
from hashlib import sha256
from pathlib import Path

# (operator laws, forward transfer, reverse transfer, standard domain, realization,
#  proof that the realization obeys the laws)
_RULES = {
    "P0509": (
        "Waiting.Laws d",
        "(Waiting.feas d accepted36 h x).mp hx", "(Waiting.feas d accepted36 h x).mpr hx",
        "(Ω : Type) (a : Waiting.Environment Ω) (hs : R15.Shape a.raw)",
        "Waiting.realize a.stream a.raw", "Waiting.rules a.stream a.raw (R15.shape a.raw hs)",
    ),
    "P0511": (
        "R15.Laws d", "(R15.feas d ha h x).mp hx", "(R15.feas d ha h x).mpr hx",
        "(p : GParam) [MeasurableSpace p.History] (a : R15.Occupation p)",
        "R15.data a", "R15.valid a ha",
    ),
    "P0514": (
        "CensoredSales.Generated d",
        "(CensoredSales.feas d h x).mp hx", "(CensoredSales.feas d h x).mpr hx",
        "(p : GParam) [MeasurableSpace p.Omega] (a : CensoredSales.Data p)",
        "CensoredSales.decode a", "CensoredSales.generated a",
    ),
    "P0515": (
        "Pricing.Generated d", "", "",
        "(p : GParam) [MeasurableSpace p.Omega] (a : R15.Shop p)",
        "R15.data a", "R15.source a",
    ),
    "P0519": (
        "ShipmentPaths.Generated d",
        "(ShipmentPaths.feas d h x).mp hx", "(ShipmentPaths.feas d h x).mpr hx",
        "(p : GParam) [MeasurableSpace p.Omega] (a : ShipmentPaths.Data p)",
        "ShipmentPaths.decode a", "ShipmentPaths.generated a",
    ),
    "P0524": (
        "InitialTime.Laws d", "(InitialTime.feasibility d h ha x).mp hx",
        "(InitialTime.feasibility d h ha x).mpr hx",
        "(p : GParam) [MeasurableSpace p.World] (a : InitialTime.Data p)",
        "InitialTime.decode a", "InitialTime.derived a",
    ),
    "P0525": (
        "Refuel.Mono d", "", "",
        "(p : GParam) [MeasurableSpace p.World] (a : R15.Voyage p)",
        "R15.data a", "R15.upward a",
    ),
    "P0526": (
        "∀ t : ℝ, 0 < t → d.powReal 0 t = 0",
        "(Discount.feasible d x).mp hx", "(Discount.feasible d x).mpr hx",
        "(p : GParam) (w00 : ℝ) (a : GInput p)",
        "Discount.realize w00 a", "Discount.elapsed w00",
    ),
    "P0530": (
        "Reflected.Laws d",
        "(Reflected.feas d ha h x).mp hx", "(Reflected.feas d ha h x).mpr hx",
        "(p : GParam) [MeasurableSpace p.World] (a : Reflected.Physical p)",
        "Reflected.decode a", "Reflected.physics a",
    ),
    "P0531": (
        "InitialAction.Flow d", "(InitialAction.feas d x).mp hx", "(InitialAction.feas d x).mpr hx",
        "(p : GParam) (a : GInput p)", "InitialAction.realize a", "InitialAction.flow a",
    ),
    "P0533": (
        """∀ π m, d.jointProbability π → d.finiteFirst m →
      (∀ e, d.borel e → d.jointMass π (fun x _ => e x) = m e ∧
        d.jointMass π (fun _ y => e y) = d.nominal e) → d.finiteJointFirst π""",
        "", "", "(p : GParam) (a : Moments.Market p)", "Moments.realize a", "Moments.finite a",
    ),
    "P0534": (
        "Exercise.Filtration d",
        "(Exercise.feas d ha h x).mp hx", "(Exercise.feas d ha h x).mpr hx",
        "(p : GParam) (a : GInput p)", "Exercise.realize a", "Exercise.sigmaClosure a",
    ),
}

_COST = {
    "P0509": "Waiting.price d h x",
    "P0511": "R15.value d x",
    "P0514": "CensoredSales.cost d x",
    "P0519": "ShipmentPaths.cost d ha x",
    "P0526": "discount36 d h x",
    "P0530": "Reflected.value d x",
    "P0531": "InitialAction.value d h x",
}

_DISCOUNT = """
-- At all other arguments, including (0, 0), the operator is arbitrary.
theorem discount36 {p : GParam} (d : GInput p)
    (h : ∀ t : ℝ, 0 < t → d.powReal 0 t = 0) (x : GPlan p) :
    (gold p).value d x = (_root_.submitted p).value d x := by
  have both36 (a t : ℝ) :
      (if a = 0 ∧ t > 0 then 0 else d.powReal a t) = d.powReal a t := by
    split
    · rename_i e
      rw [e.1, h t e.2]
    · rfl
  simp only [gold, WholeReference.model, _root_.submitted, mul_ite, mul_one, mul_zero, both36]
"""

def _body(pid, forward, reverse):
    if pid in {"P0515", "P0525"}:
        # Arbitrary inventory-dependent signal / almost-sure operator:
        # no fixed law, coding of the signal, or scenario enumeration.
        return "  exact (_root_.effective p).2 d ⟨ha, h⟩"
    if pid == "P0533":
        return """  intro plan value
  constructor
  · rintro ⟨x, ⟨⟨pr,m⟩,π,hp,_,marg,cost⟩, ob, val⟩
    exact ⟨x,⟨pr,m,π,hp,marg,cost⟩,ob,val⟩
  · rintro ⟨x, ⟨pr,m,π,hp,marg,cost⟩, ob, val⟩
    exact ⟨x,⟨⟨pr,m⟩,π,hp,h π x.mass hp m marg,marg,cost⟩,ob,val⟩"""
    start = ""
    if pid == "P0509":
        start = """  have accepted36 : Waiting.valid d :=
    ⟨⟨ha.1.1.le, ha.1.2⟩, ha.2⟩
"""
    cost = _COST.get(pid)
    # A proof for one feasible plan cannot be used until feasibility on
    # the original side has been recovered.
    fval = bval = "val"
    if cost:
        fg = cost + (" hx" if pid == "P0531" else "")
        bg = cost + (f" ({reverse})" if pid == "P0531" else "")
        fval, bval = f"({fg}).symm.trans val", f"({bg}).trans val"
    return start + f"""  intro plan value
  constructor
  · rintro ⟨x, hx, ob, val⟩
    exact ⟨x, {forward}, ob, {fval}⟩
  · rintro ⟨x, hx, ob, val⟩
    exact ⟨x, {reverse}, ob, {bval}⟩"""


def _graph(p, d):
    return f"""∀ plan value,
      _root_.PlanGraph.Reachable (_root_.WholeReference.model {p}) {d} plan value ↔
      _root_.PlanGraph.Reachable (_root_.submitted {p}) {d} plan value"""


def _derive(pid):
    law, forward, reverse, binders, data, proof = _RULES[pid]
    parameter = "(Waiting.panel Ω)" if pid == "P0509" else "p"
    extra = _DISCOUNT if pid == "P0526" else ""
    return f"""{extra}
theorem operator36 (p : GParam) (d : GInput p)
    (ha : (_root_.WholeReference.model p).accepts d)
    (h : {law}) : {_graph('p', 'd')} := by
{_body(pid, forward, reverse)}

theorem standard36 {binders}
    (ha : (_root_.WholeReference.model {parameter}).accepts ({data})) :
    {_graph(parameter, '(' + data + ')')} :=
  operator36 {parameter} ({data}) ha ({proof})
"""


_SPECIAL = {
    "P0506": "8487f8756447b1960f8c314b2ca116f3b47263cabb2086fffeb622a426ab2df3",
    "P0517": "77334a67195554bc19470c3737b4b7462ed1e9383bd2df3290e6e10533157dfb",
}
_EXTRA = {
    "P0506": ("RegularVersion.observable", "RegularVersion.independence",
              "RegularVersion.martingaleTest", "RegularVersion.faithful"),
    "P0517": ("R15.report36",),
}
TARGETS = ("R15.operator36", "R15.standard36")


def supported():
    return frozenset(_RULES) | frozenset(_SPECIAL)


def _proof(pid):
    if pid in _RULES:
        return _derive(pid)
    path = Path(__file__).with_suffix("") / (pid + ".lean")
    source = path.read_text(encoding="utf8")
    if sha256(source.encode()).hexdigest() != _SPECIAL[pid]:
        raise ValueError("Changed standard semantics proof")
    return source


def extend(pid, gate_bytes, names):
    """Append inside R15 only, preserving all previous audit obligations."""
    if pid not in supported():
        return gate_bytes, names
    end = b"\nend R15"
    if gate_bytes.count(end) != 1:
        raise ValueError("Missing or repeated interpretation namespace")
    source = _proof(pid) + "\n" + "".join("#print axioms " + n + "\n" for n in TARGETS)
    return gate_bytes.replace(end, b"\n" + source.encode() + end), [*names, *_EXTRA.get(pid, ()), *TARGETS]


def verified(pid, check):
    """Called only after the live-submission binding and theorem audits."""
    if pid not in supported() or check.get("scope") != "standard-interpretation":
        return False
    from . import semantic32
    try:
        chain = semantic32._chain(pid)
        if check.get("template_sha256") != sha256(chain["Repair"]).hexdigest():
            return False
        gate, claim, names = semantic32._gate(pid, chain["Repair"])
        if not set(TARGETS) <= set(names):
            return False
        chain["Repair"] = gate
        pins = {name: sha256(src).hexdigest() for name, src in chain.items()}
        return (check.get("claim") == claim and check.get("module_sha256") == pins
                and set(names) <= set(check.get("theorems", ())))
    except (KeyError, ValueError, OSError):
        return False
