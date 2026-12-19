"""Replay the complete native input predicate on an exact finite data witness.

Finite expansion uses the axis labels in the receipt. Auxiliary inputs are
instantiated too. Only a Lean proof excluding the SAME primary datum from every
accepted reference input can refute a typed data correspondence.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import os
import re
import shutil
import tempfile

from . import basis, general_kernel
from syntax import preflight

HERE = Path(__file__).resolve().parent
SUPPORTED = {
    "eq",
    "lt",
    "le",
    "gt",
    "ge",
    "and",
    "or",
    "not",
    "implies",
    "if",
    "ifProp",
    "add",
    "sub",
    "mul",
    "div",
    "min",
    "max",
    "nat",
    "binary",
    "prod",
    "sum",
    "all",
    "some",
}


def ground(term, shape, scope, field):
    if type(term) is int:
        return Fraction(term)
    op, *args = term
    if op in {"all", "some", "sum", "prod", "allIn", "someIn", "sumIn"}:
        name, axis = args[:2]
        labels = shape[axis]
        if op.endswith("In"):
            parent = scope[args[2]]
            # The fixture uses the full child list for EACH parent. This is a
            # concrete membership relation, shared by every use of that pair.
            if parent[0] == axis or len(shape[parent[0]]) != 1:
                raise ValueError("Ambiguous self-family")
        values = [
            ground(args[-1], shape, {**scope, name: (axis, i)}, field)
            for i in range(len(labels))
        ]
        return (op.removesuffix("In"), *values)
    if op == "size":
        return Fraction(len(shape[args[0]]))
    if op == "idxEq":
        left, right = (scope[x] for x in args)
        if left[0] != right[0]:
            raise ValueError("Cross-axis identity needs a coordinate bridge")
        return left == right
    if op == "indexValue":
        axis, i = scope[args[0]]
        return Fraction(shape[axis][i])
    if op == "at":
        return field(args[0], tuple(scope[x][1] for x in args[1:]))
    if op == "true":
        return True
    if op == "bool" and type(args[0]) is bool:
        return args[0]
    if op == "rat":
        return Fraction(*args)
    if op not in SUPPORTED:
        raise ValueError(f"Untranslated native input operator {op}")
    return (op, *(ground(t, shape, scope, field) for t in args))


def numeric(x):
    return (
        f"(({x.numerator} : ℚ) / {x.denominator})"
        if x.denominator != 1
        else f"({x.numerator} : ℚ)"
    )


def lean_term(tree):
    if type(tree) is bool:
        return "true" if tree else "false"
    if isinstance(tree, Fraction):
        return numeric(tree)
    op, *children = tree
    xs = [lean_term(x) for x in children]
    identity = {
        "all": "true",
        "and": "true",
        "some": "false",
        "or": "false",
        "sum": "(0 : ℚ)",
        "add": "(0 : ℚ)",
        "prod": "(1 : ℚ)",
        "mul": "(1 : ℚ)",
    }
    infix = {
        "all": "&&",
        "and": "&&",
        "some": "||",
        "or": "||",
        "sum": "+",
        "add": "+",
        "prod": "*",
        "mul": "*",
    }
    if op in infix:
        return "(" + (" " + infix[op] + " ").join(xs) + ")" if xs else identity[op]
    if op in {"eq", "lt", "le", "ge", "gt"}:
        operator = {"eq": "=", "lt": "<", "le": "≤", "ge": "≥", "gt": ">"}[op]
        return f"(decide ({xs[0]} {operator} {xs[1]}))"
    if op == "not":
        return "(!" + xs[0] + ")"
    if op == "implies":
        return f"((!{xs[0]}) || {xs[1]})"
    if op in ("if", "ifProp"):
        return f"(if {xs[0]} then {xs[1]} else {xs[2]})"
    if op in ("min", "max"):
        return f"({op} {xs[0]} {xs[1]})"
    if op == "nat":
        return f"(decide (0 ≤ {xs[0]} ∧ ({xs[0]}).den = 1))"
    if op == "binary":
        return f"(decide ({xs[0]} = 0 ∨ {xs[0]} = 1))"
    if op in ("sub", "div"):
        return f"({xs[0]} {'-' if op=='sub' else '/'} {xs[1]})"
    raise ValueError(op)


def operations_defined(tree):
    if not isinstance(tree, tuple):
        return True
    op, *xs = tree
    guards = [operations_defined(t) for t in xs]
    if op in ("if", "ifProp", "implies"):
        guards = [guards[0], ("implies", xs[0], guards[1])]
        if len(xs) == 3:
            guards.append(("implies", ("not", xs[0]), operations_defined(xs[2])))
    if op == "div":
        guards.append(("not", ("eq", xs[1], Fraction(0))))
    guards = [g for g in guards if g is not True]
    return ("all", *guards) if guards else True


def render(doc, spec):
    preflight(doc, native=True)
    if spec["reference_projection"]["kind"] == "reference-width":
        from . import native_width

        return native_width.render(doc, spec)
    if spec["reference_projection"]["kind"] == "collapsed-coordinate":
        from . import native_projection

        return native_projection.render(doc, spec)
    inverse = {v: k for k, v in doc["axes"].items()}
    if len(inverse) != len(doc["axes"]) or inverse.keys() != spec["axes"].keys():
        raise ValueError("Unmatched index families")
    shape = {inverse[key]: val for key, val in spec["axes"].items()}
    if any(
        len(set(labs)) != len(labs) or any(type(i) != int for i in labs)
        for labs in shape.values()
    ):
        raise ValueError("Labels must be exact distinct integers")
    plan = spec["reference_projection"]["kind"] in (
        "plan-diagonal",
        "route-slot-count",
        "same-stop-trip",
    )
    definitions = {s["id"]: s for s in doc["symbols"] if plan or s["kind"] == "input"}
    target = spec["business_field"]
    matched = [s for s in definitions.values() if s["meaning"] == target]
    relation = spec.get("comparison")
    if len(matched) != 1 or (
        not relation
        and spec["reference_projection"]["kind"]
        not in (
            "acyclic",
            "parallel",
            "loaded-compatibility",
            "two-buses",
            "one-period-bad-table",
            "route-slot-count",
        )
        and matched[0]["sort"] != "number"
    ):
        raise ValueError("Ambiguous observed datum")
    symbol = matched[0]
    values = spec["values"]
    if set(values) != {s["meaning"] for s in definitions.values()} or len(
        values
    ) != len(definitions):
        raise ValueError("Unbound or repeated input")
    for s in definitions.values():
        entry = values[s["meaning"]]
        if (
            entry["axes"] != [doc["axes"][a] for a in s["axes"]]
            or entry["sort"] != s["sort"]
            or entry.get("kind", "input") != s["kind"]
        ):
            raise ValueError("Changed input type or index order")

    def field(k, coords):
        s = definitions[k]
        if len(coords) != len(s["axes"]) or any(
            i not in range(len(shape[a])) for i, a in zip(coords, s["axes"])
        ):
            raise ValueError("Coordinate out of bounds")
        value = values[s["meaning"]]["cells"][",".join(map(str, coords))]
        if s["sort"] in ("number", "nat"):
            if type(value) not in (int, str):
                raise ValueError("Invalid rational")
            q = Fraction(value)
            if s["sort"] == "nat" and (q < 0 or q.denominator != 1):
                raise ValueError("Invalid natural-number input")
            return q
        if type(value) is not bool:
            raise ValueError("Invalid logical value")
        return value

    for name, s in definitions.items():
        for ix in product(*(range(len(shape[a])) for a in s["axes"])):
            field(name, ix)
    value = field(symbol["id"], spec["index"])
    # The same getter supplies BOTH the accepted candidate valuation and the
    # observed coordinate compared against the pinned source projection.
    if relation:
        secondary = [
            s for s in definitions.values() if s["meaning"] == relation["meaning"]
        ]
        if len(secondary) != 1 or secondary[0]["axes"] != symbol["axes"]:
            raise ValueError("Unmatched comparison coordinates")
        right = field(secondary[0]["id"], spec["index"])
        if (
            relation["op"] == "difference"
            and type(value) is Fraction
            and type(right) is Fraction
        ):
            value -= right
        elif (
            relation["op"] == "variance"
            and type(value) is Fraction
            and type(right) is Fraction
        ):
            value -= right**2
        elif relation["op"] == "both" and type(value) is bool and type(right) is bool:
            value = Fraction(int(value and right))
        else:
            raise ValueError("Unsupported projected observation")
    if spec["reference_projection"]["kind"] in ("acyclic", "parallel"):
        if value is not True:
            raise ValueError("Inconsistent relation endpoint")
        value = Fraction(1)
    if spec["reference_projection"]["kind"] == "two-buses":
        bus_axis, unit_axis = symbol["axes"]
        if (
            symbol["sort"] != "bool"
            or len(shape[bus_axis]) != 2
            or len(shape[unit_axis]) != 1
            or not all(field(symbol["id"], (bus, 0)) is True for bus in range(2))
        ):
            raise ValueError(
                "Expected one generator mapped to both distinct physical buses"
            )
        value = Fraction(2)
    if spec["reference_projection"]["kind"] == "loaded-compatibility":
        kind_axis, mode_axis = symbol["axes"]
        (label,) = [
            s for s in definitions.values() if s["meaning"] == spec["mode_label"]
        ]
        if (
            len(shape[kind_axis]) != 1
            or label["axes"] != [mode_axis]
            or label["sort"] != "nat"
            or field(label["id"], (spec["index"][1],)) <= 0
            or value is not False
        ):
            raise ValueError(
                "Expected a positive loaded mode prohibited for the sole vehicle type"
            )
        value = Fraction(0)
    if spec["reference_projection"]["kind"] == "one-period-bad-table":
        row_axis, device_axis, choice_axis = symbol["axes"]
        (periods,) = [
            s for s in definitions.values() if s["meaning"] == spec["period_count"]
        ]
        if (
            symbol["sort"] != "bool"
            or periods["axes"] != []
            or field(periods["id"], ()) != 1
            or [len(shape[a]) for a in (row_axis, device_axis, choice_axis)]
            != [1, 1, 2]
            or shape[choice_axis] != [0, 1]
            or field(symbol["id"], (0, 0, 0)) is not True
            or field(symbol["id"], (0, 0, 1)) is not False
        ):
            raise ValueError(
                "Expected exactly one listed failed schedule of the two choices"
            )
        value = Fraction(1)
    rows = [
        r
        for r in doc["formulas"]
        if r["kind"] == "input" or (plan and r["kind"] == "constraint")
    ]
    exprs = [ground(r["expr"], shape, {}, field) for r in rows]
    if plan:
        (objective,) = [r for r in doc["formulas"] if r["kind"] == "objective"]
        expression = ground(objective["expr"], shape, {}, field)
        exprs.append(("eq", expression, Fraction(spec.get("objective", 7))))
    flags = [lean_term(t) for t in (*exprs, *(operations_defined(x) for x in exprs))]
    declarations = "\n".join(
        f"private def row{i} : Bool := {e}\nprivate theorem check{i} : row{i} = true := by unfold row{i}; first | decide | (norm_num [min_def, max_def] <;> decide)"
        for i, e in enumerate(flags)
    )
    conjunction = " && ".join(f"row{i}" for i in range(len(flags))) or "true"
    ref = spec["reference_projection"]
    # Declaration comes from the checked-in, source-pinned business dictionary.
    # Submission strings are data and are never interpolated as Lean identifiers.
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ref["field"]):
        raise ValueError("Invalid trusted reference accessor")
    variables = [f"i{j}" for j in range(ref["arity"])]
    access = " ".join(["d." + ref["field"], *variables])
    # Infer all index types from this exact source getter, including dependent
    # Fin types. Explicit typed Nat accessor makes a changed source sort fail.
    binders = "".join(" (" + v + " : _)" for v in variables)
    support = ""
    if ref["kind"] == "two-buses":
        claim = """∀ (p : Parameter) (d : Input p) (g : G p) (u v : B p), u ≠ v →
          ¬ (d.bus g = u ∧ d.bus g = v)"""
        prf = """  intro p d g u v ne pair
  exact ne (pair.1.symm.trans pair.2)"""
    elif ref["kind"] == "cluster-path-cost":
        (edge,) = symbol["axes"]

        def get(role, *ix):
            (ident,) = [
                s["id"]
                for s in definitions.values()
                if s["meaning"] == spec["roles"][role]
            ]
            return field(ident, ix)

        incident = next(
            s for s in definitions.values() if s["meaning"] == spec["roles"]["incident"]
        )
        vertices = shape[incident["axes"][1]]
        if (
            len(vertices) != 3
            or len(shape[edge]) != 3
            or spec["index"] != [0]
            or value != 2
        ):
            raise ValueError("Expected a depot and a two-customer cluster")
        ends = [j for j in range(3) if get("incident", 0, j)]
        if (
            len(ends) != 2
            or any(get("depot", j) or not get("member", j, 0) for j in ends)
            or get("external", 0)
            or get("c_prime", 0) != 2
            or any(get("c", j) != 1 for j in range(3))
        ):
            raise ValueError(
                "The observed internal edge must have distance one and quoted path cost two"
            )
        support = """private abbrev param : Parameter := ⟨2,1⟩
"""
        claim = """∀ (d : Input param) (i j : Fin 2), (model param).accepts d →
      i ≠ j → d.road (some i) (some j) = 1 → d.insideCost i j ≠ (observed:ℝ)"""
        prf = """  intro d i j hd neq road
  have same : d.cluster i=d.cluster j := Subsingleton.elim _ _
  obtain ⟨_,_,_,best⟩ := hd.2.2.2.2 i j neq same
  have short := best [j] (by
    refine ⟨by simp [neq],[],rfl,?_⟩
    intro k
    have mem : k=i ∨ k=j := by
      have hk : k.val < 2 := k.isLt
      have hi : i.val < 2 := i.isLt
      have hj : j.val < 2 := j.isLt
      by_contra! h
      have eq : i.val ≠ j.val := fun e=>neq (Fin.ext e)
      have ni : k.val ≠ i.val := fun e=>h.1 (Fin.ext e)
      have nj : k.val ≠ j.val := fun e=>h.2 (Fin.ext e)
      omega
    simp [mem,Subsingleton.elim (d.cluster k) (d.cluster i)])
  change d.insideCost i j ≤ d.road (some i) (some j)+0 at short
  rw [road,add_zero] at short
  norm_num [observed]
  linarith
"""
    elif ref["kind"] == "route-slot-count":
        if any(len(labels) != 1 for labels in shape.values()) or value != 3:
            raise ValueError("Expected one flight and three uses of one slot")

        def selected(role):
            (subject,) = [
                s for s in definitions.values() if s["meaning"] == spec["roles"][role]
            ]
            return field(subject["id"], (0,) * len(subject["axes"]))

        if (
            selected("allowed_route") is not True
            or selected("scenario_slot") is not True
            or selected("delta") != 1
            or selected("z") != 1
        ):
            raise ValueError("The selected active route must execute the only flight")
        support = """private def eventCount {p : Parameter} (d : Input p) (s : S p) (o : Slot s) (c : Copy s) : Int :=
  (if d.departureInSlot s o c then 1 else 0) + (if d.arrivalInSlot s o c then 1 else 0)
"""
        claim = """∀ (p : Parameter) (d : Input p) (x : Plan p), p.flights=1 →
     (model p).feasible d x → ∀ s a o cs, x.route s a=some cs →
      ((cs.map (eventCount d s o)).sum : Int) ≠ 3"""
        prf = """  intro p d x one hx s a o cs route
  have nodup := (hx.1 s a cs route).1
  have same (a b : L p) : a=b := by
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    change _ < p.flights at ha hb
    omega
  cases cs with
  | nil => norm_num
  | cons c rest =>
    cases rest with
    | nil =>
      cases h0 : d.departureInSlot s o c <;> cases h1 : d.arrivalInSlot s o c <;>
        norm_num [eventCount,h0,h1]
    | cons c' tail =>
      have ne := (List.nodup_cons.mp nodup).1
      exact False.elim (ne (by simp [same (d.copyOf s c) (d.copyOf s c')]))
"""
    elif ref["kind"] == "same-stop-trip":
        if (
            shape[inverse[spec["node_axis"]]] != [0]
            or len(shape[inverse[spec["trip_axis"]]]) != 1
            or len(shape[inverse[spec["hub_axis"]]]) != 1
            or shape[inverse[spec["path_axis"]]]
        ):
            raise ValueError(
                "Expected one core trip on a one-stop network with one hub"
            )

        def trip_role(ident):
            name = spec["roles"][ident]
            (s,) = [v for v in definitions.values() if v["meaning"] == name]
            return field(s["id"], (0,))

        if (
            trip_role("core") is not True
            or trip_role("latent") is not False
            or trip_role("or") != 0
            or trip_role("de") != 0
        ):
            raise ValueError(
                "The observed core trip must start and end at the only stop"
            )
        support = """private abbrev param : Parameter := ⟨1,1,1,0,fun _=>0,fun _=>0⟩
private def sourceInput : Input param := ⟨fun _=>0,fun _=>0,fun _=>0,fun _ _=>false,
  fun _ _=>0,fun _ _ _=>0,fun _ _ _=>0,fun _=>1,fun _ _ _ _=>false,fun _ _=>0,fun _ _=>0,0⟩
"""
        claim = """(model param).accepts sourceInput ∧ ∀ (d : Input param) (x : Plan param), ¬ (model param).feasible d x"""
        prf = """  refine ⟨fun _ _ _=>Subsingleton.elim _ _,?_⟩
  intro d x hx
  have flow:=hx.2.2.2.1 (Sum.inl 0) 0
  have org : d.origin (.inl 0)=(0:N param) := Subsingleton.elim _ _
  have hub : d.hubNode 0=(0:N param) := Subsingleton.elim _ _
  simp [Fin.sum_univ_one,org,hub] at flow"""
    elif plan:
        if any(len(labs) != 1 for labs in shape.values()) or value != 1:
            raise ValueError(
                "Expected a singleton parcel, zone and robot with an active delivery"
            )
        by_role = {r: values[m]["cells"] for r, m in spec["roles"].items()}
        q = {
            r: numeric(Fraction(next(iter(c.values())))).replace("ℚ", "ℝ")
            for r, c in by_role.items()
        }
        if (
            Fraction(next(iter(by_role["zone"].values())))
            != shape[symbol["axes"][1]][0]
        ):
            raise ValueError("Unmatched home zone")
        support = """noncomputable section
private abbrev param : Parameter := ⟨1,1,fun _ => 1⟩
private def input : Input param where
  home := fun _ => 0
"""
        arities = {
            "weight": 1,
            "size": 1,
            "weightLimit": 0,
            "sizeLimit": 0,
            "distance": 2,
            "distanceLimit": 0,
            "truckCapacity": 0,
            "robotCapacity": 0,
            "truckUnit": 0,
            "robotUnit": 0,
            "truckFixed": 0,
            "robotFixed": 0,
        }
        for r, n in arities.items():
            support += (
                f"  {r} := "
                + ("fun " + " ".join("_" for i in range(n)) + " => " if n else "")
                + q[r]
                + "\n"
            )
        claim = "(model param).accepts input ∧ ∀ x : (model param).Raw input, (model param).feasible input x → ((model param).observe input x).deliver 0 0 0 ≠ true"
        prf = """  refine ⟨True.intro,?_⟩
  intro x hx active
  change x.deliver 0 0 0 = true at active
  have h := hx.2.2.2.2.2.2 0 0 0 0 (by norm_num [input])
  norm_num [WholeReference.bit, active] at h
"""
    elif ref["kind"] == "one-period-bad-table":
        claim = """∀ (p : Parameter) (d : Input p), p.extraPeriods = 0 →
      (model p).accepts d → ∀ a b : Schedule p, (a ∈ d.bad ↔ b ∈ d.bad)"""
        prf = """  intro p d period hd a b
  have eq : evaluationPeriod a = evaluationPeriod b := by
    funext u
    apply Fin.ext
    have ha := (evaluationPeriod a u).isLt
    have hb := (evaluationPeriod b u).isLt
    change _ < p.extraPeriods + 1 at ha hb
    omega
  have er : reliability d a = reliability d b := by
    simp only [reliability, eq]
  exact (hd.2.2.2.2.2.1 a).trans (by rw [er]; exact (hd.2.2.2.2.2.1 b).symm)"""
    elif ref["kind"] == "loaded-compatibility":
        claim = """∀ (p : Parameter) (d : Input p) (l : FleetContinuationScopes.L p),
      (model p).accepts d →
        (if (match d with
              | .inl z => z.data.allowed l
              | .inr z => z.allowed l) then (1 : ℚ) else 0) ≠ observed"""
        prf = """  intro p d l hd
  cases d with
  | inl z =>
    have h : z.data.allowed l = true := hd.2 l
    simp [h, observed]
  | inr z =>
    have h : z.allowed l = true := hd.2 l
    simp [h, observed]"""
    elif ref["kind"] == "acyclic":
        if (
            len(symbol["axes"]) != 2
            or symbol["axes"][0] != symbol["axes"][1]
            or spec["index"] != [0, 0]
        ):
            raise ValueError("Expected a self precedence on one operation")
        claim = "∀ (p : Parameter) (d : Input p) i, (model p).accepts d → d.predecessor i i ≠ true"
        prf = """  intro p d i hd cycle
  obtain ⟨rank, increases⟩ := hd.2.2.2.1
  exact (Nat.lt_irrefl _) (increases i i cycle)
"""
    elif ref["kind"] == "parallel":

        def bound_meaning(m):
            (ident,) = [k for k, s in definitions.items() if s["meaning"] == m]
            return ident

        head = bound_meaning(spec["head"])
        tail = bound_meaning(spec["station_tail"])
        edge, hub = symbol["axes"]
        if (
            len(shape[edge]) != 2
            or len(shape[hub]) != 1
            or definitions[head]["axes"][0] != edge
            or len(shape[definitions[head]["axes"][1]]) != 1
            or definitions[head]["axes"] != definitions[tail]["axes"]
        ):
            raise ValueError("Expected two identified arcs, one hub and one terminal")
        if not all(
            field(symbol["id"], (i, 0)) is True
            and field(head, (i, 0)) is True
            and field(tail, (i, 0)) is False
            for i in range(2)
        ):
            raise ValueError("Endpoints do not coincide")
        claim = "∀ (p : Parameter) (d : Input p) (a b : Fin p.arcs), (model p).accepts d → a ≠ b → ¬ (d.origin a = d.origin b ∧ d.destination a = d.destination b)"
        prf = """  intro p d a b legal distinct same
  have inj := legal.2.2.2.2.2.2.2
  exact distinct (inj (Prod.ext same.1 same.2))
"""
    elif ref["kind"] == "extreme":
        trajectory_axes = symbol["axes"]
        if [len(shape[a]) for a in trajectory_axes] != [3, 1, 1] or any(
            len(labs) != 1 for a, labs in shape.items() if a != trajectory_axes[0]
        ):
            raise ValueError("Expected three scalar trajectories")
        knots = [field(symbol["id"], (i, 0, 0)) for i in range(3)]
        if knots != [0, 1, 2]:
            raise ValueError("Changed extreme-point witness")
        support = """private abbrev param : Parameter := ⟨1,1,1,1,0,2⟩
private noncomputable def mix (v : Vertex param) : ℝ := if v.val=1 then 0 else 1/2
"""
        claim = "∀ d : Input param, (∀ v j t, d.vertex v j t = (v.val : ℝ)) → ¬ (model param).accepts d"
        prf = """  intro d co legal
  have pos (u : Vertex param) : 0 ≤ mix u := by unfold mix; split <;> norm_num
  have total : (∑ u : Fin 3, mix u) = 1 := by norm_num [Fin.sum_univ_succ,mix]
  have mean (j : Load param) (t : Period param) :
      (∑ u : Fin 3, mix u * d.vertex u j t) = d.vertex 1 j t := by
    simp only [co]
    norm_num [Fin.sum_univ_succ,mix]
  have same := legal.2 (1 : Vertex param) mix pos total mean 0 (by norm_num [mix])
  have bad := congrFun (congrFun same (0:Load param)) (0:Period param)
  norm_num [co] at bad
"""
    elif ref["kind"] == "empty-service":
        owner = inverse[spec["owner_axis"]]
        child = inverse[spec["child_axis"]]
        if (
            len(shape[owner]) != 1
            or shape[child]
            or symbol["axes"][0] != owner
            or value != 1
        ):
            raise ValueError(
                "Expected an offered service with one cycle per vehicle and no route legs"
            )
        claim = "∀ (p : Parameter) (d : Input p) s, (model p).accepts d → p.legs s ≠ 0"
        prf = "  intro p d s h; exact Nat.ne_of_gt ((h.2.2.2 s).1)"
    elif ref["kind"] == "empty-frequency-grid":
        owner = inverse[spec["owner_axis"]]
        child = inverse[spec["child_axis"]]
        if len(shape[owner]) != 1 or shape[child] or symbol["axes"] != [owner]:
            raise ValueError(
                "Expected one transport arc with zero candidate frequencies"
            )
        claim = "∀ (p : Parameter) (d : Input p) a, (model p).accepts d → p.frequencies a ≠ 0"
        prf = "  intro p d a h; exact Nat.ne_of_gt ((h.1 a).1)"
    elif ref["kind"] == "common-scalar":
        if len(symbol["axes"]) != 1 or len(shape[symbol["axes"][0]]) != 2:
            raise ValueError("Expected two instances of the same business field")
        first, second = (field(symbol["id"], (i,)) for i in range(2))
        if value != first or first == second:
            raise ValueError("A discrepancy requires distinct observed values")
        rhs = numeric(second)
        claim = f"∀ (p : Parameter) (d : Input p), ¬ (({access} : ℝ) = (observed : ℝ) ∧ ({access} : ℝ) = (({rhs} : ℚ) : ℝ))"
        prf = f"  intro p d h\n  apply (show (observed : ℝ) ≠ (({rhs} : ℚ) : ℝ) by norm_num [observed]) (h.1.symm.trans h.2)"
    elif ref["kind"] == "Nat":
        claim = f"∀ (p : Parameter) (d : Input p){binders}, (({access} : Nat) : ℚ) ≠ observed"
        a, b = value.numerator, value.denominator
        prf = f"""  intro p d {' '.join(variables)} h
  have e : (({access} : Nat) : ℚ) * {b} = {a} := by unfold observed at h; linarith
"""
        if a < 0:
            prf += f"  have hn : (0 : ℚ) ≤ (({access} : Nat) : ℚ) := by positivity\n  linarith\n"
        else:
            prf += (
                f"  have hn : ({access}) * {b} = {a} := by exact_mod_cast e\n  omega\n"
            )
    elif ref["kind"] == "comparison":
        if not relation or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ref["other"]):
            raise ValueError("Invalid reviewed pair")
        other = " ".join(["d." + ref["other"], *variables])
        if relation["op"] == "difference":
            claim = f"∀ (p : Parameter) (d : Input p){binders}, (model p).accepts d → ({access} - {other} : ℝ) ≠ (observed : ℝ)"
        elif relation["op"] == "variance":
            claim = f"∀ (p : Parameter) (d : Input p){binders}, (model p).accepts d → ({access} - {other}^2 : ℝ) ≠ (observed : ℝ)"
        else:
            claim = f"∀ (p : Parameter) (d : Input p){binders} j, (model p).accepts d → (if {access}=j ∧ {other}=j then (1:ℚ) else 0) ≠ observed"
        prf = ref["proof"]
    elif ref["kind"] == "Bool":
        claim = f"∀ (p : Parameter) (d : Input p){binders}, (if ({access} : Bool) then (1 : ℚ) else 0) ≠ observed"
        prf = f"  intro p d {' '.join(variables)}\n  cases {access} <;> norm_num [observed]"
    elif ref["kind"] == "real-domain":
        claim = f"∀ (p : Parameter) (d : Input p){binders}, (model p).accepts d → ({access} : ℝ) ≠ (observed : ℝ)"
        prf = ref["proof"]
    else:
        raise ValueError("Missing source domain proof")
    source = (
        f"""import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
open WholeReference
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
{support}
{declarations}
private def observed : ℚ := {numeric(value)}
theorem nativeInputCounterexample : ({conjunction}) = true ∧ ({claim}) := by
  constructor
  · simp only [{", ".join("check"+str(i) for i in range(len(flags)))}, Bool.and_self]
  ·
"""
        + "\n".join("  " + line for line in prf.splitlines())
        + "\n#print axioms nativeInputCounterexample\n"
    )
    return source, [r["id"] for r in rows], str(value)


def check(pid, doc, folder, lean, *, artifact_dir=None):
    profiles = json.loads((HERE / "native_domain_witnesses.json").read_bytes())
    spec = profiles.get(pid)
    if spec is None:
        return None
    normalized = lambda f: sha256(f.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if (
        normalized(folder / "mathematical_model.tex") != spec["tex"]
        or normalized(folder / "lean" / "WholeReference.lean") != spec["formal"]
    ):
        return None
    for name, expected in spec.get("dependencies", {}).items():
        if (
            not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", name)
            or normalized(folder / "lean" / name) != expected
        ):
            return None
    source, rows, value = render(doc, spec)
    with tempfile.TemporaryDirectory(prefix="or-native-domain-") as t:
        work = Path(t)
        core = general_kernel._core(
            lean, Path(os.getenv("RCO_WHOLE_CORE_CACHE", str(work / "core")))
        )
        for module in general_kernel.CORE:
            name = module.with_suffix(".olean").name
            shutil.copyfile(core / name, work / name)
        basis.native_runner(pid, lean, folder, work)
        output = basis.rows.run_lean(
            basis.with_mathlib(lean), work, ["--stdin"], source
        )
        basis.rows.audit(output, ["nativeInputCounterexample"])
    if artifact_dir is not None:
        (artifact_dir / (pid + ".lean")).write_bytes(source.encode())
    if spec["reference_projection"]["kind"] == "route-slot-count":
        return dict(
            whole="different",
            stage="lean-native-input-witness",
            reason="提交的路线表允许唯一航班在一个时隙占用三次，其完整选线方案也通过了提交公式。原题每条航班在同一路线最多执行一次，每次至多贡献一次起飞和一次到达。表的文字说明要求由实际路线生成。",
            certificate=dict(
                scope="derived-route-data",
                direction="submission-to-reference",
                business_field=spec["business_field"],
                observed=value,
                included_rows=rows,
                candidate_value=spec["objective"],
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                source_tex_sha256=spec["tex"],
                source_lean_sha256=spec["formal"],
            ),
        )
    if spec["reference_projection"]["kind"] == "same-stop-trip":
        return dict(
            whole="different",
            stage="lean-native-plan-witness",
            reason="允许起讫点相同的单节点出行时，提交的源汇项相消，零流量方案通过全部原始公式且成本为零。固定参考公式优先取起点项，要求净流出为一；任何方案都无法达到。在起讫不同的范围内，此反例不适用。",
            certificate=dict(
                scope="feasible-plan",
                direction="submission-to-reference",
                business_field=spec["business_field"],
                included_rows=rows,
                candidate_value=spec["objective"],
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                source_tex_sha256=spec["tex"],
                source_lean_sha256=spec["formal"],
            ),
        )
    if spec["reference_projection"]["kind"] == "plan-diagonal":
        return dict(
            whole="different",
            stage="lean-native-plan-witness",
            reason="显式给出的对角距离超过阈值时，提交漏掉同一包裹的距离限制。共同输入上的机器人配送方案通过了提交的全部约束，原模型无法实现该方案。",
            certificate=dict(
                scope="feasible-plan",
                business_field=spec["business_field"],
                included_rows=rows,
                candidate_value=7,
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                source_tex_sha256=spec["tex"],
                source_lean_sha256=spec["formal"],
            ),
        )
    rule = spec["reference_projection"]["kind"]
    if rule in ("reference-width", "collapsed-coordinate"):
        return dict(
            whole="different",
            stage="lean-native-input-witness",
            reason=spec["description"],
            certificate=dict(
                scope="input-domain",
                direction="reference-to-submission",
                witness_kind=rule,
                business_field=spec["business_field"],
                observed=value,
                reviewed_rows=rows,
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                source_tex_sha256=spec["tex"],
                source_lean_sha256=spec["formal"],
            ),
        )
    detail = {
        "two-buses": "同一台机组在提交的接入关系中同时属于两个不同母线，全部输入条件均通过。原题把机组接入母线定义为单值函数，同一机组不能同时归属这两个母线。",
        "cluster-path-cost": "同簇只有两名客户，两人之间的路费为 1。原模型的最短簇内路径费用至多为 1，提交公式允许把该费用和目标使用的有效边费用同时填成 2。",
        "one-period-bad-table": "一个规划期、一台设备时，末期维护与期内不维护读取同一期故障概率，两份计划在原模型中必定同时合格或同时不合格。提交的输入公式允许只列一份不合格。提交在集合说明中要求表准确，但公式未验证该条件。",
        "loaded-compatibility": "提交允许某种载货方式与唯一车型不相容。固定的 Lean 参考接口在阶段模型和全时域模型中均要求所有载货方式相容。反例定位到参考接口的有限成本范围，论文中的扩展成本范围需另行比较。",
        "empty-service": "有两个场站和双向连接时，提交的全部输入公式仍允许一个服务每辆车完成一次循环、却没有任何区段。原题要求每个循环服务至少有一个航段。",
        "empty-frequency-grid": "提交的输入公式接受一条没有任何候选班次频率的运输弧。原模型要求每条弧的候选频率集合非空。",
        "common-scalar": "提交的全部输入条件允许两个站点的光伏容量上限分别为 1 和 2。原题的所有站点共用同一个上限。",
        "extreme": "提交的输入公式接受三条标量轨迹 0、1、2。轨迹 1 是另外两条的中点，原题要求每条给定轨迹均为极点。",
        "acyclic": "提交的输入公式接受一道工序为自身的直接前序。原题的拓扑次序严格递增，排除了该输入。字段说明中提到了无环性。",
        "parallel": "提交接受两条具有相同起讫点的不同连接，原题要求起讫点对唯一标识一条连接。",
    }.get(rule, f"提交的全部输入条件接受该观测值 {value}，原题对同一业务数据的限制排除该值。")
    return dict(
        whole="different",
        stage="lean-native-input-witness",
        reason=detail,
        certificate=dict(
            scope="input-domain",
            direction="submission-to-reference",
            business_field=spec["business_field"],
            witness_kind=rule,
            **(
                {"reference_scope": "finite costs in all loaded modes"}
                if rule == "loaded-compatibility"
                else {}
            ),
            **(
                {}
                if rule in ("parallel", "extreme", "acyclic")
                else dict(indexed_position=spec["index"], observed=value)
            ),
            checked_input_rows=rows,
            source_accessor=spec["reference_projection"]["field"],
            **({"comparison": spec["comparison"]} if "comparison" in spec else {}),
            proof_source_sha256=sha256(source.encode()).hexdigest(),
            source_tex_sha256=spec["tex"],
            source_lean_sha256=spec["formal"],
        ),
    )
