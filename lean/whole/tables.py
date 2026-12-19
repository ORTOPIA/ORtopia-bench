"""Tabular paper models with a fixed Lean reference and a formula-meaning submission profile."""
import json
from pathlib import Path
import re

from whole.basis import binding, rows


PROFILE_ERRORS = {}


def specs():
    for pid, folder in rows.problem_dirs().items():
        path = folder / "lean/ModelSpec.json"
        if path.exists():
            yield pid, folder, json.loads(path.read_bytes())


def term(expr, kinds, env=None):
    """Compile the referee's authored, versioned formula tree into a Lean expression."""
    env = {} if env is None else env
    if type(expr) is int:
        return f"({expr} : ℝ)"
    op, *args = expr
    if op == "rat":
        a, b = args
        if type(a) is not int or type(b) is not int or b <= 0:
            raise ValueError("Invalid exact fraction in the reference")
        return f"(({a} : ℝ) / {b})"
    if op == "at":
        base = "d" if kinds[args[0]] == "input" else "x"
        return "(" + " ".join([base + "." + args[0], *(env[a] for a in args[1:])]) + ")"
    if op == "idxEq":
        return f"({env[args[0]]} = {env[args[1]]})"
    if op == "indexValue":
        return f"(({env[args[0]]}.val) : ℝ)"
    if op in ("all", "some", "sum"):
        name, axis, child = args
        var = "idx" + str(len(env))
        body = term(child, kinds, {**env, name: var})
        binder = {"all": "∀", "some": "∃", "sum": "∑"}[op]
        return f"({binder} {var} : Fin p.{axis}, {body})"
    if op == "true":
        return "True"
    if op == "bool":
        return "true" if args == [True] else "false"
    a = [term(x, kinds, env) for x in args]
    if op == "binary":
        return f"({a[0]} = 0 ∨ {a[0]} = 1)"
    if op == "nat":
        return f"(∃ n : Nat, {a[0]} = (n : ℝ))"
    if op == "not":
        return f"(¬ {a[0]})"
    if op in ("if", "ifProp"):
        return f"(if {a[0]} then {a[1]} else {a[2]})"
    infix = {"mul": "*", "div": "/", "add": "+", "sub": "-", "le": "≤", "lt": "<",
             "ge": "≥", "gt": ">", "eq": "=", "and": "∧", "or": "∨", "implies": "→"}
    return "(" + (" " + infix[op] + " ").join(a) + ")"


def render_reference(spec):
    doc = spec["model"]
    symbols = doc["symbols"]
    kinds = {s["id"]: s["kind"] for s in symbols}
    labels = [*doc["axes"], *kinds, *(r["id"] for r in doc["formulas"])]
    if any(not re.fullmatch("[a-z][A-Za-z0-9]*", s) for s in labels):
        raise ValueError("Invalid trusted model identifier")
    lines = ["import ModelJudge", "import Mathlib.Data.Real.Basic", "import Mathlib.Algebra.BigOperators.Fin",
             "", "-- Generated from this problem's ModelSpec.json, grounded in mathematical_model.tex.",
             "namespace WholeReference", "open scoped BigOperators", "set_option autoImplicit false",
             "set_option linter.unusedVariables false", "", "structure Parameter where"]
    lines += [f"  {name} : Nat" for name in doc["axes"]]
    for struct, kind in [("Input", "input"), ("Plan", "decision")]:
        lines += ["", f"structure {struct} (p : Parameter) where"]
        for s in symbols:
            if s["kind"] == kind:
                typ = " → ".join([*("Fin p." + ax for ax in s["axes"]),
                                  {"number": "ℝ", "bool": "Bool"}[s["sort"]]])
                lines.append(f"  {s['id']} : {typ}")
    lines += ["", "abbrev Value (_ : Parameter) := ℝ"]
    groups = {"input": [], "constraint": [], "objective": []}
    for r in doc["formulas"]:
        kind, name = r["kind"], r["id"]
        lines += ["", "-- " + r["meaning"],
                  f"noncomputable def {name} (p : Parameter) (d : Input p)" +
                  ("" if kind == "input" else " (x : Plan p)") +
                  (" : ℝ :=" if kind == "objective" else " : Prop :="),
                  "  by classical exact " + term(r["expr"], kinds)]
        groups[kind].append(name + (" p d" if kind == "input" else " p d x"))
    lines.extend(["", "noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where",
                  "  Raw := fun _ => Plan p", "  accepts := fun d => " + (" ∧ ".join(groups["input"]) or "True"),
                  "  feasible := fun d x => " + (" ∧ ".join(groups["constraint"]) or "True"),
                  "  observe := fun _ x => x", "  value := fun d x => " + groups["objective"][0],
                  "  sense := ." + doc["sense"], "", "end WholeReference", ""])
    return "\n".join(lines)


def registered_profiles(profile_type):
    result = {}
    PROFILE_ERRORS.clear()
    for pid, folder in rows.problem_dirs().items():
        path = folder / "lean/ModelSpec.json"
        if not path.is_file():
            continue
        try:
            spec = json.loads(path.read_bytes())
            if not spec.get("submission_enabled", False):
                continue
            if binding(pid, folder) != "paper-reference":
                raise ValueError("Missing pinned paper reference")
            if (folder / "lean/WholeReference.lean").read_text(encoding="utf-8") != render_reference(spec):
                raise ValueError("Formula tree diverged from the fixed Lean reference")
            result[pid] = profile_from_spec(profile_type, spec)
        except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
            PROFILE_ERRORS[pid] = str(error)
    return result


def profile_from_spec(profile_type, spec):
    doc = spec["model"]
    axes = {a: ([desc], "p." + a) for a, desc in doc["axes"].items()}
    symbols = {s["id"]: ([s["meaning"]], s["axes"], s["kind"], s["sort"],
                          ("d." if s["kind"] == "input" else "x.") + s["id"]) for s in doc["symbols"]}
    rows_by_tag = {r["id"]: (r["kind"], [r["meaning"]], "WholeReference." + r["id"] +
                       (" p d" if r["kind"] == "input" else " p d x")) for r in doc["formulas"]}
    names = ["WholeReference.model", *("WholeReference." + name for name in rows_by_tag)]
    return profile_type(axes, symbols, rows_by_tag, tuple(names), tuple(spec["witnesses"]))
