"""Typed dependent-index lowering for the assortment and segment formulation."""

from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace
import json
import os
import shutil
import tempfile
from . import basis, general_kernel
from syntax import preflight

HERE = Path(__file__).resolve().parent
PROFILE = json.loads((HERE / "native_assortment_roles.json").read_bytes())


def compile_document(doc):
    preflight(doc, native=True)
    axes = {k: PROFILE["axes"][v] for k, v in doc["axes"].items()}
    if sorted(axes.values()) != sorted(PROFILE["axes"].values()):
        raise ValueError("Unmatched assortment index families")
    symbols = {}
    for s in doc["symbols"]:
        f = PROFILE["fields"][s["meaning"]]
        if (s["sort"], s["kind"], [axes[a] for a in s["axes"]]) != (
            f["sort"],
            f["kind"],
            f["axes"],
        ):
            raise ValueError("Unmatched typed business field")
        symbols[s["id"]] = f
    if sorted(v["field"] for v in symbols.values()) != sorted(
        v["field"] for v in PROFILE["fields"].values()
    ):
        raise ValueError("Incomplete assortment coordinates")
    infix = {
        "add": "+",
        "mul": "*",
        "sub": "-",
        "div": "/",
        "eq": "=",
        "ge": "≥",
        "le": "≤",
        "gt": ">",
        "lt": "<",
        "implies": "→",
        "and": "∧",
        "or": "∨",
    }

    def term(tree, ctx):
        if type(tree) is int:
            return f"({tree}:ℝ)"
        op, *a = tree
        if op in ("all", "allIn", "sum", "sumIn", "someIn"):
            v, axis = a[:2]
            ax = axes[axis]
            name = f"j{len(ctx)}"
            if v in ctx:
                raise ValueError("Shadowed index")
            if op.endswith("In"):
                if ax != "pieces" or ctx[a[2]][1] != "nests":
                    raise ValueError("Unknown nested segment index")
                parent = ctx[a[2]][0]
                typ = "Piece " + parent
            else:
                if ax == "pieces":
                    raise ValueError("Segments require their owning nest")
                parent = None
                typ = "Fin p." + ax
            body = term(a[-1], {**ctx, v: (name, ax, parent)})
            binder = (
                "∀" if op.startswith("all") else "∑" if op.startswith("sum") else "∃"
            )
            return f"({binder} {name} : {typ}, {body})"
        if op == "at":
            f = symbols[a[0]]
            inds = [ctx[q] for q in a[1:]]
            if [i[1] for i in inds] != f["axes"]:
                raise ValueError("Different coordinate order")
            for j, i in enumerate(inds):
                if i[1] == "pieces" and (j == 0 or inds[j - 1][0] != i[2]):
                    raise ValueError("Wrong segment owner")
            return (
                "("
                + ("d." if f["kind"] == "input" else "x.")
                + f["field"]
                + "".join(" " + i[0] for i in inds)
                + ")"
            )
        if op == "bool":
            return "true" if a[0] else "false"
        if op == "binary":
            q = term(a[0], ctx)
            return f"({q}=0 ∨ {q}=1)"
        if op == "ifProp":
            test, yes, no = (term(t, ctx) for t in a)
            return f"(if {test} then {yes} else {no})"
        if op == "eq" and len(a) == 2:

            def label(t):
                return type(t) is list and len(t) == 2 and t[0] == "indexValue"

            def succ(t):
                return (
                    type(t) is list
                    and len(t) == 3
                    and t[0] == "add"
                    and label(t[1])
                    and t[2] == 1
                )

            for left, right in (a, a[::-1]):
                if label(left) and succ(right):
                    i, j = ctx[left[1]], ctx[right[1][1]]
                    if i[1:] != j[1:] or i[1] != "pieces":
                        raise ValueError("Invalid segment successor")
                    return f"({i[0]}.val = {j[0]}.val+1)"
        if op == "not":
            return "(¬ " + term(a[0], ctx) + ")"
        if op in infix and (len(a) == 2 or (op in ("and", "or") and len(a) >= 2)):
            if (
                op == "div"
                and a[1]
                != ["at", next(k for k, v in symbols.items() if v["field"] == "c")]
                and not (
                    a[1][0] == "add"
                    and a[1][1]
                    == ["at", next(k for k, v in symbols.items() if v["field"] == "c")]
                    and a[1][2][0] == "sum"
                )
            ):
                raise ValueError("Unreviewed partial term")
            return "(" + (" " + infix[op] + " ").join(term(t, ctx) for t in a) + ")"
        raise ValueError("Unsupported assortment expression: " + op)

    order = "w_bounds x_binary y_binary x_tilde_nonnegative x_tilde_at_most_w x_tilde_selection_upper x_tilde_selection_lower y_tilde_nonnegative y_tilde_at_most_w y_tilde_selection_upper y_tilde_selection_lower z_bounds s_bounds normalization group_utility level_order level_below_segment next_segment_below_level joint_item_upper joint_segment_upper joint_lower resources".split()
    input_order = ["positive_c", "lower_denominator", "compatible_bounds"]
    names = {r["id"]: r for r in doc["formulas"] if r["kind"] != "objective"}
    if (
        set(names) != set(order + input_order)
        or any(names[k]["kind"] != "input" for k in input_order)
        or any(names[k]["kind"] != "constraint" for k in order)
    ):
        raise ValueError("New or missing rows require a whole transfer proof")
    ordered = [names[k] for k in input_order + order] + [
        r for r in doc["formulas"] if r["kind"] == "objective"
    ]
    rows = {k: [] for k in ("input", "constraint", "objective")}
    divisors = []

    def visit(t):
        if not isinstance(t, list):
            return
        if t[0] == "div":
            divisors.append(term(t[2], {}))
        for x in t[1:]:
            visit(x)

    for r in ordered:
        rows[r["kind"]].append(term(r["expr"], {}))
        visit(r["expr"])
    if len(rows["objective"]) != 1:
        raise ValueError("A single objective is required")
    defs = ""
    for k, name in [
        ("input", "accepts"),
        ("constraint", "feasible"),
        ("objective", "value"),
    ]:
        xs = rows[k]
        plan = " (x : Numeric p)" if k != "input" else ""
        defs += (
            f"def {name} (p : Parameter) (d : Input p){plan} : {'ℝ' if k=='objective' else 'Prop'} :=\n  "
            + (" ∧\n  ".join(xs) if xs else "True")
            + "\n"
        )
    defs += (
        "def defined (p : Parameter) (d : Input p) : Prop := "
        + " ∧ ".join("(" + v + " ≠ 0)" for v in sorted(set(divisors)))
        + "\n"
    )
    return defs, doc["sense"]


def render(doc):
    definitions, sense = compile_document(doc)
    template = (HERE / "native_assortment_transfer.lean").read_text(encoding="utf8")
    return template.replace("-- INSERT COMPILED ROWS", definitions).replace(
        "-- INSERT SENSE", "." + sense
    )


def check(pid, doc, folder, lean, *, artifact_dir=None):
    if pid != "P0095":
        return None
    dg = lambda f: sha256(f.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if (
        dg(folder / "mathematical_model.tex") != PROFILE["tex"]
        or dg(folder / "lean/WholeReference.lean") != PROFILE["lean"]
    ):
        return None
    src = render(doc)
    with tempfile.TemporaryDirectory(prefix="or-assortment-") as td:
        work = Path(td)
        core = general_kernel._core(
            lean, Path(os.getenv("RCO_WHOLE_CORE_CACHE", str(work / "core")))
        )
        for module in general_kernel.CORE:
            n = module.with_suffix(".olean").name
            shutil.copyfile(core / n, work / n)
        basis.native_runner(pid, lean, folder, work)
        basis.compile_module(lean, work, HERE / "NativeTransfer.lean")
        output = basis.rows.run_lean(basis.with_mathlib(lean), work, ["--stdin"], src)
        basis.rows.audit(
            output,
            ["NativeAssortment.wholeCertificate", "NativeAssortment.definedOnDomain"],
        )
    if artifact_dir:
        (artifact_dir / (pid + ".lean")).write_bytes(src.encode())
    return dict(
        whole="not-graded",
        stage="lean-native-transfer",
        reason="Lean 已证明商品选择、分群分段的可行方案及其目标值双向保持。",
        certificate=dict(
            scope="whole",
            theorem="∀ p, ModelJudge.Equivalent (WholeReference.model p) (candidate p)",
            proof_source_sha256=sha256(src.encode()).hexdigest(),
            reference_tex_sha256=PROFILE["tex"],
        ),
    )
