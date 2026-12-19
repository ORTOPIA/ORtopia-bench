"""Check that a public coefficient is shared by the submitted expression at two source coordinates."""


def canonical(expr, axes, symbols, scope=None, *, allow_shadow=False, depth=0):
    scope = {} if scope is None else scope
    if not isinstance(expr, list):
        return expr
    op, *args = expr
    if op in ("all", "sum", "prod", "some", "allIn", "sumIn", "someIn"):
        local, axis = args[:2]
        if local in scope and not allow_shadow:
            raise ValueError("Shadowed index")
        slot = depth
        parent = [scope[args[2]]] if op.endswith("In") else []
        return [
            op,
            axes[axis],
            *parent,
            canonical(
                args[-1],
                axes,
                symbols,
                {**scope, local: slot},
                allow_shadow=allow_shadow,
                depth=depth + 1,
            ),
        ]
    if op == "at":
        return [op, symbols[args[0]]["meaning"], *[scope[a] for a in args[1:]]]
    if op == "size":
        return [op, axes[args[0]]]
    if op in ("idxEq", "indexValue"):
        return [op, *[scope[a] for a in args]]
    return [
        op,
        *[
            canonical(a, axes, symbols, scope, allow_shadow=allow_shadow, depth=depth)
            for a in args
        ],
    ]


def calls(tree, meaning):
    if not isinstance(tree, list):
        return
    if len(tree) >= 2 and tree[0] == "at" and tree[1] == meaning:
        yield tree[2:]
    for child in tree[1:]:
        yield from calls(child, meaning)


def render(doc, spec):
    meaning = spec["business_field"]
    fields = {s["id"]: s for s in doc["symbols"]}
    shape = sorted(
        [
            [s["meaning"], s["sort"], [doc["axes"][a] for a in s["axes"]]]
            for s in fields.values()
            if s["kind"] == "input"
        ]
    )
    if shape != spec["input_schema"]:
        raise ValueError("The public input representation changed")
    matches = []
    for r in doc["formulas"]:
        tree = canonical(r["expr"], doc["axes"], fields)
        loc = list(calls(tree, meaning))
        if not loc:
            continue
        if r["kind"] != spec["row_kind"] or tree != spec["expression"] or len(loc) != 1:
            raise ValueError("The reviewed coefficient use changed")
        matches.append((r["id"], loc[0]))
    if len(matches) != 1:
        raise ValueError("Expected a unique typed occurrence")
    row, formal_slots = matches[0]
    # Both queries refer to the very same submitted array at the coordinates
    # extracted from the actual formula. The public time/resource slot varies.
    args = []
    for probe in spec["probes"]:
        coords = [probe[str(i)] for i in formal_slots]
        if any(type(x) is not int or x < 0 for x in coords):
            raise ValueError("Invalid finite coordinate")
        args.append(" ".join(map(str, coords)))
    if args[0] != args[1]:
        raise ValueError("The candidate distinguishes the two observations")
    coefficient = " → ".join(["Nat"] * len(formal_slots) + ["ℝ"])
    look = ["(c " + a + ")" if a else "c" for a in args]
    a, b = spec["source_observations"]
    source = (
        """import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference
noncomputable section
"""
        + spec["source_witness"]
        + "\n"
        + f"""theorem nativeInputCounterexample :
    (model param).accepts input ∧
    ¬ ∃ c : {coefficient}, {look[0]} = {a} ∧ {look[1]} = {b} := by
  refine ⟨sourceAccepts,?_⟩
  rintro ⟨c,h0,h1⟩
  have diff := h0.symm.trans h1
  norm_num [input,param] at diff
#print axioms nativeInputCounterexample
"""
    )
    return source, [row], spec["observed"]
