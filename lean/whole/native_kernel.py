"""Compile native rows over reviewed business coordinates and check whole theorems in Lean."""

from hashlib import sha256
import json
import os
import re
from pathlib import Path
import shutil
import tempfile
from types import SimpleNamespace

from . import basis, general_kernel, submit
from syntax import preflight

HERE = Path(__file__).resolve().parent
PROFILES = json.loads((HERE / "native_kernel_roles.json").read_bytes())

HEADER = """import WholeReference
import NativeTransfer
import Pilot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
open WholeReference ModelJudge
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
"""


def extract_objective_graph(doc):
    """Recognize a free real objective variable defined by one exact equality."""
    objectives = [row for row in doc["formulas"] if row["kind"] == "objective"]
    if len(objectives) != 1:
        return doc, None
    target = objectives[0]["expr"]
    if not isinstance(target, list) or len(target) != 2 or target[0] != "at":
        return doc, None
    name = target[1]
    symbol = next((s for s in doc["symbols"] if s["id"] == name), None)
    if not symbol or (symbol["kind"], symbol["sort"], symbol["axes"]) != (
        "decision",
        "number",
        [],
    ):
        return doc, None

    def uses(expr):
        return isinstance(expr, list) and (
            expr == target or any(uses(v) for v in expr[1:])
        )

    other_uses = [
        r for r in doc["formulas"] if r["kind"] != "objective" and uses(r["expr"])
    ]
    if len(other_uses) != 1 or other_uses[0]["kind"] != "constraint":
        return doc, None
    row = other_uses[0]
    equation = row["expr"]
    if not isinstance(equation, list) or len(equation) != 3 or equation[0] != "eq":
        return doc, None
    left, right = equation[1:]
    if left == target and not uses(right):
        expression = right
    elif right == target and not uses(left):
        expression = left
    else:
        return doc, None
    reduced = dict(
        doc,
        symbols=[s for s in doc["symbols"] if s is not symbol],
        formulas=[
            dict(r, expr=expression) if r is objectives[0] else r
            for r in doc["formulas"]
            if r is not row
        ],
    )
    return reduced, {"objective_var": name, "defining_row": row["id"]}


def domain_conditions(expr):
    """Domain of each partial operation, under its bound indices and active branch."""
    if not isinstance(expr, list):
        return []
    op, *args = expr
    if op in ("all", "some", "sum", "prod"):
        name, axis, body = args
        return [["all", name, axis, c] for c in domain_conditions(body)]
    if op in ("if", "ifProp", "implies"):
        cond = args[0]
        guard = ["eq", cond, ["bool", True]] if op == "if" else cond
        checks = domain_conditions(cond)
        checks += [["implies", guard, c] for c in domain_conditions(args[1])]
        if op != "implies":
            checks += [
                ["implies", ["not", guard], c] for c in domain_conditions(args[2])
            ]
        return checks
    checks = [c for arg in args for c in domain_conditions(arg)]
    if op == "div":
        denom = args[1]
        if type(denom) is int:
            if denom == 0:
                raise ValueError("Division by zero cannot be certified")
        else:
            checks.append(["not", ["eq", denom, 0]])
    if op == "sqrt":
        checks.append(["ge", args[0], 0])
    return checks


def expand_memberships(tree, axes, relations, scope=None):
    """Keep regional subset sums and quantifiers guarded by actual membership."""
    if not isinstance(tree, list):
        return tree
    op, *args = tree
    scope = scope or {}
    if op in ("allIn", "someIn", "sumIn"):
        name, axis, parent, body = args
        if (
            not isinstance(parent, str)
            or (scope.get(parent), axes[axis]) not in relations
        ):
            raise ValueError("Unbound subset or parent coordinate")
        guard = ["at", relations[scope[parent], axes[axis]], parent, name]
        term = expand_memberships(body, axes, relations, {**scope, name: axes[axis]})
        if op == "sumIn":
            return ["sum", name, axis, ["ifProp", guard, term, 0]]
        if op == "allIn":
            return ["all", name, axis, ["implies", guard, term]]
        return ["some", name, axis, ["and", guard, term]]
    if op in ("all", "some", "sum", "prod"):
        name, axis, body = args
        return [
            op,
            name,
            axis,
            expand_memberships(body, axes, relations, {**scope, name: axes[axis]}),
        ]
    return [op, *[expand_memberships(a, axes, relations, scope) for a in args]]


def compile_rows(pid, doc, *, independent=None):
    preflight(doc, native=True)
    profile = PROFILES[pid]
    axes = {key: profile["axes"].get(meaning) for key, meaning in doc["axes"].items()}
    if None in axes.values() or sorted(axes.values()) != sorted(
        profile["axes"].values()
    ):
        raise ValueError("Unbound or duplicated index set")
    symbols = {}
    orders = {}
    bindings = {}
    for sym in doc["symbols"]:
        rule = profile["fields"].get(sym["meaning"])
        signature = [axes[a] for a in sym["axes"]]
        if rule is None or (sym["kind"], sym["sort"], signature) != (
            rule["kind"],
            rule["sort"],
            rule["axes"],
        ):
            raise ValueError("Unbound field or axis signature")
        local = sym["id"]
        access = (independent or {}).get(sym["meaning"], rule["access"])
        symbols[local] = ([], signature, sym["kind"], sym["sort"], access)
        orders[local] = signature
        bindings[local] = sym["meaning"]
    if sorted(bindings.values()) != sorted(profile["fields"]):
        raise ValueError("Missing or repeated business coordinate")
    shape = SimpleNamespace(
        axes={v: ([], ("p" if pid == "P0062" else "p." + v)) for v in axes.values()},
        symbols=symbols,
        binder_types=profile.get("binder_types", {}),
    )

    def validate_arity(tree):
        if isinstance(tree, list) and tree:
            op = tree[0]
            if (
                op in ("size", "sizeIn", "indexConst")
                and axes[tree[1]] in shape.binder_types
            ):
                raise ValueError(
                    "Cardinality or positional indexing requires a finite axis"
                )
            if (
                op in ("prod", "sum", "sumIn", "allIn", "someIn")
                and axes[tree[2]] in shape.binder_types
            ):
                raise ValueError(
                    "Only ordinary quantifiers can bind a prescribed admissible set"
                )
            if isinstance(op, str) and op in submit.INFIX and len(tree) != 3:
                raise ValueError("Unsupported infix arity")
            for child in tree[1:]:
                validate_arity(child)

    def check_label_usage(term, scope):
        if not isinstance(term, list) or not term:
            return
        if term[0] in ("all", "some", "sum", "prod"):
            _, name, axis, body = term
            check_label_usage(body, {**scope, name: axes[axis]})
            return
        if term[0] == "indexValue":
            raise ValueError("An absolute label requires a separate coordinate proof")
        if term[0] == "eq" and len(term) == 3:
            left, right = term[1:]

            def label(t):
                return isinstance(t, list) and len(t) == 2 and t[0] == "indexValue"

            if (
                pid == "P0063"
                and label(left)
                and label(right)
                and {scope.get(left[1]), scope.get(right[1])} <= {"nodes", "hubs"}
            ):
                return

            def successor(t):
                return (
                    isinstance(t, list)
                    and len(t) == 3
                    and t[0] == "add"
                    and label(t[1])
                    and t[2] == 1
                )

            if pid == "P0062" and (
                (successor(left) and label(right)) or (successor(right) and label(left))
            ):
                return
        for sub in term[1:]:
            check_label_usage(sub, scope)

    def conjuncts(expr):
        if isinstance(expr, list) and expr[0] == "and":
            for part in expr[1:]:
                yield from conjuncts(part)
        else:
            yield expr

    def business_labels(term, scope):
        if not isinstance(term, list):
            return term
        op, *args = term
        if op in ("all", "sum", "some", "prod"):
            var, axis, body = args
            return [op, var, axis, business_labels(body, {**scope, var: axes[axis]})]
        if op == "indexValue" and scope[args[0]] == "hubs":
            return ["at", extra_label, args[0]]
        return [op, *[business_labels(a, scope) for a in args]]

    if pid == "P0063":
        extra_label = "hubNodeLabel"
        while extra_label in symbols:
            extra_label += "_"
        symbols[extra_label] = (
            [],
            ["hubs"],
            "input",
            "number",
            "fun k => ((d.node k).val : ℝ)",
        )
        orders[extra_label] = ["hubs"]
    relations = {}
    for parent, child, access in profile.get("memberships", []):
        local = "groupMember"
        while local in symbols:
            local += "_"
        relations[parent, child] = local
        symbols[local] = ([], [parent, child], "input", "prop", access)
        orders[local] = [parent, child]
    groups = {"input": [], "constraint": [], "objective": [], "defined": []}
    for row in doc["formulas"]:
        validate_arity(row["expr"])
        check_label_usage(row["expr"], {})
        tree = business_labels(row["expr"], {}) if pid == "P0063" else row["expr"]
        if relations:
            tree = expand_memberships(tree, axes, relations)
        terms = [tree] if row["kind"] == "objective" else conjuncts(tree)
        conditions = domain_conditions(tree)
        if row["kind"] == "input" and conditions:
            raise ValueError(
                "Partial input expressions require an independent domain proof"
            )
        for condition in conditions:
            lean = submit.expression(
                condition,
                shape,
                {k: k for k in symbols},
                orders,
                axes,
                {},
                input_only=False,
            )
            if lean not in groups["defined"]:
                groups["defined"].append(lean)
        for term in terms:
            groups[row["kind"]].append(
                submit.expression(
                    term,
                    shape,
                    {k: k for k in symbols},
                    orders,
                    axes,
                    {},
                    input_only=row["kind"] == "input",
                )
            )
    if len(groups["objective"]) != 1 or doc["sense"] not in ("min", "max"):
        raise ValueError("A signed scalar objective is required")
    return groups


def source(pid, doc):
    groups = compile_rows(pid, doc)
    parameters = {
        "P0074": (
            " (n dx dy : ℝ)",
            " (p.samples : ℝ) (p.observationDim : ℝ) (p.allocationDim : ℝ)",
        ),
        "P0111": (
            " (a b : ℝ) (f : Features p)",
            " (d.maxExposure : ℝ) (d.maxMenu : ℝ) (direct p)",
        ),
        "P0310": (
            " (members : Fin p.groups → Fin p.regions → Prop) (amount : Fin p.groups → ℝ)",
            " (fun g i => d.regionGroup i = g) (groupDemand d)",
        ),
        "P0429": (" (enabled : Fin p.node → Bool)", " (fun _ => true)"),
        "P0414": (
            " (dualTable : Fin p.customer → Fin p.facility → Bool)",
            " (fun j i => d.eligible i j)",
        ),
        "P0045": (
            " (nGroups : ℝ) (nMembers : Fin p.groups → ℝ)",
            " (p.groups : ℝ) (fun g => (d.size g : ℝ))",
        ),
        "P0062": (" (horizon targetValue : ℝ)", " (p : ℝ) (d.target.getD 0)"),
    }
    args, view = parameters.get(pid, ("", ""))
    coordinates = {
        "P0062": "toBusiness x",
        "P0063": "toBusiness x",
        "P0176": "x.business",
        "P0111": "menu x",
    }
    head = " (p : Parameter) (d : Input p)"
    raw = "NativePlan p" if pid in coordinates else "Plan p"
    observe = coordinates.get(pid, "x")
    if pid == "P0074":
        raw, observe = "Audit74.Choice ℝ p.samples p.allocationDim", "(x.a, x.b)"
    plan = f" (x : {raw})"
    prefix_file = HERE / "native_kernel_proofs" / f"{pid}-prefix.lean"
    prefix = prefix_file.read_text(encoding="utf8") if prefix_file.exists() else ""
    if pid == "P0062":
        prefix = (HERE / "submit_storage_lemmas.lean").read_text(
            encoding="utf8"
        ) + prefix
    predicates = []
    for label, terms, parameters, kind in [
        ("nativeInputs", groups["input"], head + args, "Prop"),
        ("nativeFeasible", groups["constraint"], head + args + plan, "Prop"),
        ("nativeObjective", groups["objective"], head + args + plan, "ℝ"),
    ]:
        predicates.append(
            "def "
            + label
            + parameters
            + " : "
            + kind
            + " :=\n  "
            + (" ∧ ".join(terms) or "True")
            + "\n"
        )
    defs = f"""def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => {raw}
  accepts := fun d => nativeInputs p d{view}
  feasible := fun d x => nativeFeasible p d{view} x
  observe := fun _ x => {observe}
  value := fun d x => nativeObjective p d{view} x
  sense := .{doc['sense']}
"""
    if groups["defined"]:
        predicates.append(
            "def nativeDefined"
            + head
            + args
            + plan
            + " : Prop :=\n  "
            + " ∧ ".join(groups["defined"])
            + "\n"
        )
        feasible_hyp = f" (hf : nativeFeasible p d{view} x)" if pid == "P0111" else ""
        defs += f"theorem operationsDefined (p : Parameter) (d : Input p) (x : {raw}) (hd : (model p).accepts d){feasible_hyp} : nativeDefined p d{view} x := by\n"
        if pid == "P0111":
            defs += """  have h : ∀ i, 0 < x.total i := by unfold nativeFeasible at hf; pickNativeRow hf
  unfold nativeDefined
  (repeat' apply And.intro) <;> intros <;> exact ne_of_gt (h _)
"""
        elif pid == "P0310":
            defs += """  rcases hd with ⟨_,_,bounds,_,_,_,total⟩
  have gaps (g : Fin p.groups) := bounds g
  simp only [nativeDefined]
  (repeat' apply And.intro) <;> intros <;> first | assumption | solve_by_elim [ne_of_gt] |
    solve_by_elim [sub_ne_zero.mpr,Ne.symm,ne_of_gt,And.left,And.right]
"""
        elif pid == "P0074":
            defs += "  have hn : 0 < p.samples := hd.1\n  simp [nativeDefined, Nat.ne_of_gt hn]\n"
        elif pid == "P0045":
            defs += """  have safe (g j : Fin p.groups) (h : g ≠ j) : (d.size g : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast d.posCompared g j h)
  simp only [nativeDefined]
  (repeat' apply And.intro) <;> intros <;> solve_by_elim [safe, Ne.symm]
"""
        elif pid == "P0414":
            defs += """  have positive : 0 < d.vehicleCap := hd
  simpa [nativeDefined] using ne_of_gt positive
"""
        else:
            defs += "  simp_all [nativeDefined]\n"
    # Projections are tried by Lean against the entire required proposition.
    # The same proof accepts any order of the participant's conjunction.
    clauses = groups["constraint"]
    choices = [
        "exact ($h)" + ".2" * i + (".1" if i < len(clauses) - 1 else "")
        for i in range(len(clauses))
    ]
    projector = (
        'local macro "pickNativeRow" h:ident : tactic => '
        + chr(96)
        + "(tactic| first | "
        + " | ".join(choices)
        + ")\n"
    )
    if not choices:
        projector = ""
    independent = PROFILES[pid].get("independent_inputs")
    if independent is not None:
        raw_rows = compile_rows(pid, doc, independent=independent["bindings"])["input"]
        predicates.append(
            "def nativeLooseInputs"
            + independent["parameters"]
            + " : Prop :=\n  "
            + (" ∧ ".join(raw_rows) or "True")
            + "\n"
        )
    imports = "import Mathlib.Data.Real.Sqrt\n" if pid == "P0074" else ""
    if pid in ("P0310", "P0111"):
        imports = "import Mathlib.Algebra.Order.BigOperators.Group.Finset\n"
    return imports + HEADER + prefix + projector + "\n".join(predicates) + defs


def render(pid, doc, *, opposite=None, domain_only=False):
    preflight(doc, native=True)
    reduced, graph = extract_objective_graph(doc)
    if graph and any(
        s["id"] == graph["objective_var"] and s["meaning"] in PROFILES[pid]["fields"]
        for s in doc["symbols"]
    ):
        reduced, graph = doc, None
    declarations = source(pid, reduced)
    bridges = list(PROFILES[pid].get("data_proofs", []))
    if "theorem operationsDefined " in declarations:
        bridges.append("operationsDefined")
    witness = PROFILES[pid].get("domain_witness")
    if domain_only and (not witness or opposite):
        raise ValueError("No independent domain witness is registered")
    if opposite:
        # A literal direction is a search hint. Lean must still refute the actual pair.
        body = f"""
private def testParameter : Parameter := by first | exact 1 | exact () | constructor <;> exact 1
theorem wholeVerdict : ¬ (∀ p, ModelJudge.Equivalent (model p) (candidate p)) := by
  intro both
  have conflict := (both testParameter).1
  change ModelJudge.Sense.{opposite} = ModelJudge.Sense.{doc["sense"]} at conflict
  cases conflict
"""
        bridges = [n for n in bridges if n == "operationsDefined"]
    else:
        body = (HERE / "native_kernel_proofs" / (pid + ".lean")).read_text(
            encoding="utf-8"
        )
    if witness and not opposite:
        premise = (HERE / "native_kernel_proofs" / (pid + "-witness.lean")).read_text(
            encoding="utf8"
        )
        if domain_only:
            body = f"theorem wholeVerdict : ¬ (∀ p, ModelJudge.Equivalent (model p) (candidate p)) := by\n  apply {witness['lemma']}\n  {witness['tactic']}\n"
            bridges = [n for n in bridges if n == "operationsDefined"]
        body = premise.rstrip() + "\n\n" + body
    subject = (
        "(NativeTransfer.objectiveGraph (candidate p))" if graph else "(candidate p)"
    )
    claim = "∀ p, ModelJudge.Equivalent (WholeReference.model p) " + subject
    positive = "wholeVerdict"
    negative = "wholeVerdict"
    if graph:
        positive = (
            "(fun p => (NativeTransfer.objectiveGraph_iff _ _).mpr (wholeVerdict p))"
        )
        negative = "(fun h => wholeVerdict (fun p => (NativeTransfer.objectiveGraph_iff _ _).mp (h p)))"
    footer = f"""
def certifiedResult : Pilot.Finding ({claim}) := by
  first | exact .equivalent {positive} | exact .different {negative}
#reduce certifiedResult.status
#print axioms certifiedResult
"""
    finder = PROFILES[pid].get("finding_declaration")
    if finder and not opposite and not domain_only:
        result = finder
        if graph:
            result = f"""match {finder} with
  | .equivalent h => .equivalent (fun p => (NativeTransfer.objectiveGraph_iff _ _).mpr (h p))
  | .different h => .different (fun both => h (fun p => (NativeTransfer.objectiveGraph_iff _ _).mp (both p)))
  | .unknown => .unknown"""
        footer = f"\ndef certifiedResult : Pilot.Finding ({claim}) := {result}\n#reduce certifiedResult.status\n#print axioms certifiedResult\n"
    return (
        declarations
        + body
        + footer
        + "".join(f"#print axioms {name}\n" for name in bridges),
        claim,
        graph,
        bridges,
    )


def check(pid, doc, folder, lean, *, artifact_dir=None):
    """Only a compiled and axiom-audited whole theorem can promote a result."""
    from .native_intake import reference_sense

    hint, _ = reference_sense(pid, folder)
    opposite = hint if hint and hint != doc["sense"] else None
    script, claim, graph, bridges = render(pid, doc, opposite=opposite)
    if basis.binding(pid, folder) != "paper-reference":
        raise ValueError("Expected a pinned native Lean reference")
    domain_only = False
    with tempfile.TemporaryDirectory(prefix="ortopia-native-kernel-") as tmp:
        work = Path(tmp)
        core = general_kernel._core(
            lean, Path(os.getenv("RCO_WHOLE_CORE_CACHE", str(work / "core")))
        )
        for module in general_kernel.CORE:
            name = module.with_suffix(".olean").name
            shutil.copyfile(core / name, work / name)
        basis.native_runner(pid, lean, folder, work)
        basis.compile_module(lean, work, HERE / "NativeTransfer.lean")
        compiler = basis.with_mathlib(lean)
        try:
            output = basis.rows.run_lean(compiler, work, ["--stdin"], script)
        except ValueError:
            if opposite or not PROFILES[pid].get("domain_witness"):
                raise
            # A concrete domain refutation does not depend on plan transfer.
            domain_only = True
            script, claim, graph, bridges = render(pid, doc, domain_only=True)
            output = basis.rows.run_lean(compiler, work, ["--stdin"], script)
        basis.rows.audit(output, ["certifiedResult", *bridges])
        grades = re.findall(r"(?m)^Pilot\.Status\.(equivalent|different)\s*$", output)
        if len(grades) != 1:
            raise ValueError("Lean returned no unique certified status")
    if artifact_dir is not None:
        (artifact_dir / (pid + "-generated.lean")).write_bytes(script.encode())
    grade = grades[0]
    return dict(
        whole=grade,
        stage="lean-native-transfer",
        reason=(
            "Lean 证明两个模型的优化方向相反。"
            if opposite
            else (
                PROFILES[pid]["domain_witness"]["reason"]
                if domain_only
                else PROFILES[pid]
                .get("outcome_text", {})
                .get(grade, PROFILES[pid]["finding"])
            )
        ),
        certificate=dict(
            **({"proof_scope": "input-domain"} if domain_only else {}),
            theorem=claim if grade == "equivalent" else "¬ (" + claim + ")",
            data_proofs=bridges,
            objective_graph=graph,
            method="Lean 4.8.0 kernel",
            proof_source_sha256=sha256(script.encode()).hexdigest(),
            trusted_lemma_sha256=basis.rows.source_digest(
                (HERE / "NativeTransfer.lean").read_bytes()
            ),
            reference_tex_sha256=basis.rows.source_digest(
                (folder / "mathematical_model.tex").read_bytes()
            ),
        ),
    )
