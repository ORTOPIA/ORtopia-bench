"""Generate a field-domain certificate for a proposed P0007 public-path projection."""

from hashlib import sha256
from itertools import islice
from pathlib import Path
import re
import shutil
from subprocess import TimeoutExpired
import tempfile

import ast_frontend as ast
from whole_support import audit, run_lean
from counterexample_budget import get_budget


HERE = Path(__file__).resolve().parent
EVAL = HERE.parent
AXES = {"cargo", "path", "arc"}
MODULES = [
    EVAL.parent / "lean_equivalence/ModelJudge.lean",
    EVAL / "Pilot.lean",
    EVAL / "ModelAST.lean",
    EVAL / "P0007/Contract.lean",
    EVAL / "IndexProjection.lean",
]


def _renamed(tree, fields, axes, bound):
    """Map participant names to generated field/binder names for the existing compiler."""
    if type(tree) is int:
        return tree
    op, *args = tree
    if op == "at":
        return [op, fields[args[0]], *(bound[i] for i in args[1:])]
    if op in ast.BINDERS:
        fresh = "i" + str(len(bound))
        while fresh in bound.values():
            fresh += "x"
        return [op, fresh, axes[args[1]], _renamed(args[2], fields, axes, {**bound, args[0]: fresh})]
    if op == "bool":
        return tree
    return [op, *(_renamed(a, fields, axes, bound) for a in args)]


def _witnesses():
    # Keep the original all-unit, two-cargo witness first. Sparse masks allow
    # both conflicting cargoes on path zero, but exclude other paths.
    sizes = [(2, 1, 1, False), (2, 2, 1, True), (2, 1, 2, False), (3, 2, 1, False),
             (2, 2, 1, False), (3, 2, 2, True), (2, 3, 2, True), (3, 1, 1, False)]
    for profiles in (((1, 1), (2, 2)), ((1, 0), (3, 1))):
        for cargoes, paths, arcs, sparse in sizes:
            for cargo_value, other_value in profiles:
                yield (cargoes, paths, arcs, sparse, cargo_value, other_value)


def _source(rows, declarations, axis_map, mask_id, incidence_id, budget):
    names = {}
    fields = {}
    members = []
    for decl in declarations:
        if decl["kind"] == "decision":
            continue
        local = decl["id"]
        name = f"v{len(fields)}"
        names[local] = name
        axes = [axis_map[a] for a in decl["axes"]]
        if not set(axes) <= AXES:
            raise ValueError("Unexpected P0007 axis")
        sort = "scalar" if decl["sort"] == "number" else decl["sort"]
        fields[name] = {"axes": axes, "sort": sort, "group": "input"}
        field_type = " → ".join([*(f"Fin p.{a}" for a in axes), ast.SORTS[sort]])
        members.append(f"  {name} : {field_type}")

    def canonical_access(local, indices):
        field = names[local]
        return " ".join(["d." + field, *(indices[a] for a in fields[field]["axes"])])

    idx = {"cargo": "k", "path": "r", "arc": "a"}
    mask = canonical_access(mask_id, idx)
    incidence = canonical_access(incidence_id, idx)
    cmd = [
        "import ModelAST", "import Contract", "import IndexProjection",
        "open Contract Pilot", "set_option linter.unusedVariables false", "set_option autoImplicit false",
        "structure SubmittedData (p : Parameter) where", *members,
        "def CanRepresent (p : Parameter) (d : SubmittedData p) : Prop :=",
        f"  IndexProjection.Representable (fun k r => {mask}) (fun k r a => {incidence})",
    ]
    compile_term = ast.expression_compiler(fields, AXES)
    labels = []
    for i, row in enumerate(rows):
        tree = _renamed(row["expr"], names, axis_map, {})
        _, term = compile_term(tree, {}, True, "prop")
        label = f"input{i}"
        labels.append(label)
        cmd += [f"def {label} (p : Parameter) (d : SubmittedData p) : Prop := ModelAST.eval p.num {term}"]
    body = " ∧ ".join(name + " p d" for name in labels) or "True"
    cmd.append(f"def Legal (p : Parameter) (d : SubmittedData p) : Prop := {body}")
    cmd.append("abbrev Claim := ∀ (p : Parameter) (d : SubmittedData p), Legal p d → CanRepresent p d")
    cases = []
    for n, (cargoes, paths, arcs, sparse, cargo_value, other_value) in enumerate(
            islice(_witnesses(), budget), 1):
        cmd += [f"def world{n} : Parameter := ⟨Pilot.integers, {cargoes}, {paths}, {arcs}⟩",
                f"def witness{n} : SubmittedData world{n} where"]
        values = {}
        for local, name in names.items():
            axes, sort = fields[name]["axes"], fields[name]["sort"]
            args = [f"z{i}" for i in range(len(axes))]
            number = cargo_value if "cargo" in axes else other_value
            value = {"scalar": f"({number} : Int)", "bool": "true", "prop": "True"}[sort]
            values[local] = {"kind": "constant", "value": number if sort == "scalar" else True}
            if local == incidence_id or (local == mask_id and sparse):
                axis = "cargo" if local == incidence_id else "path"
                pos = axes.index(axis)
                value = f"({args[pos]}.val == 0)"
                values[local] = {"kind": f"true-iff-{axis}-index-is-zero", f"{axis}_index_position": pos}
            prefix = f"fun {' '.join(args)} => " if args else ""
            cmd.append(f"  {name} := {prefix}{value}")
        point = f"(0 : Fin {paths}) (0 : Fin {arcs}) rfl"
        cmd += [f"theorem refute{n} (legal : Legal world{n} witness{n}) : ¬ Claim := by",
                "  intro allInputs", f"  obtain ⟨_, hu⟩ := allInputs world{n} witness{n} legal",
                f"  have clash := (hu (0 : Fin {cargoes}) {point}).trans",
                f"    (hu (1 : Fin {cargoes}) {point}).symm",
                "  change true = false at clash", "  cases clash"]
        cases.append({"dimensions": {"cargo": cargoes, "path": paths, "arc": arcs}, "fields": values})
    cmd += [
        "def searchResult : Nat × Finding Claim := by",
        "  first", "  | refine ⟨0, Finding.equivalent ?_⟩", "    intro p d h",
        "    apply IndexProjection.representable_iff _ _ |>.mpr",
        "    intro k l r a hk hl",
    ]
    if labels:
        cmd.append("    unfold Legal at h")
        hypotheses = [f"h{i}" for i in range(len(labels))]
        if len(labels) > 1:
            cmd.append("    rcases h with ⟨" + ", ".join(hypotheses) + "⟩")
        else:
            cmd.append("    have h0 := h")
        cmd.append("    simp only [" + ", ".join([*labels, "ModelAST.eval"]) + "] at " + " ".join(hypotheses))
        cmd += ["    first", *(f"    | solve | apply {h} <;> first | assumption | constructor <;> assumption"
                               for h in hypotheses)]
    else:
        cmd.append("    assumption")
    for n in range(1, len(cases) + 1):
        unfold = ", ".join(["Legal", *labels, "ModelAST.eval", f"world{n}", f"witness{n}",
                            "Pilot.integers", "Pilot.binary"])
        if n > 1:
            # The core evaluator has no general Decidable instance for finite
            # existentials. Expand the small concrete domains using proved lemmas.
            unfold += ", Fin.exists_fin_one, Fin.exists_fin_two"
        cmd += [f"  | refine ⟨{n}, Finding.different (refute{n} ?_)⟩",
                f"    solve | simp only [{unfold}] <;> decide"]
    cmd += ["  | exact ⟨0, .unknown⟩", "def checked : Finding Claim := searchResult.2",
            "#print axioms checked", "#reduce checked.status", "#reduce searchResult.1"]
    return "\n".join(cmd) + "\n", cases


def verify(doc, declarations, axis_map, mask_id, incidence_id, lean):
    """Call after public preflight and business identity/shape checks. Returns a field result only."""
    rows = [r for r in doc["formulas"] if r["kind"] == "input"]
    budget = get_budget()
    source, cases = _source(rows, declarations, axis_map, mask_id, incidence_id, budget)
    report = {
        "mask_symbol": mask_id, "incidence_symbol": incidence_id,
        "checked_input_rows": [r["id"] for r in rows],
        "counterexample_budget": budget,
        "proof": {"name": "checked", "lean_source": source,
                  "source_sha256": sha256(source.encode()).hexdigest(),
                  "imports_sha256": {p.name: sha256(p.read_bytes()).hexdigest() for p in MODULES}},
    }
    if not lean:
        raise RuntimeError("Lean 4.8.0 is required for the index certificate")
    lean = str(Path(lean).resolve()) if Path(lean).is_file() else lean
    with tempfile.TemporaryDirectory(prefix="rco-field-") as directory:
        build = Path(directory)
        if "version 4.8.0," not in run_lean(lean, build, ["--version"]):
            raise RuntimeError("Use Lean 4.8.0 for the field certificate")
        for module in MODULES:
            shutil.copyfile(module, build / module.name)
            run_lean(lean, build, ["-o", module.stem + ".olean", module.name])
        try:
            out = run_lean(lean, build, ["--stdin"], source)
        except TimeoutExpired:
            return {**report, "status": "unknown", "reason": "field proof search timed out"}
        except ValueError as exc:
            if "(deterministic) timeout" in str(exc):
                return {**report, "status": "unknown", "reason": "field proof search exhausted its budget"}
            raise
    audit(out, ["checked"])
    status = re.findall(r"^(?:Pilot\.)?Status\.(equivalent|different|unknown)\s*$", out, re.M)
    if len(status) != 1:
        raise RuntimeError("Incomplete field proof result")
    report["status"] = status[0]
    report["proof"]["audit"] = out.strip()
    case = re.findall(r"^([0-9]+)\s*$", out, re.M)
    if len(case) != 1:
        raise RuntimeError("Missing witness index in field proof result")
    number = int(case[0])
    if status[0] == "different":
        if not 1 <= number <= len(cases):
            raise RuntimeError("Field counterexample has no matching witness")
        report["witness_number"] = number
        report["witness"] = cases[number - 1]
    elif number != 0:
        raise RuntimeError("Unexpected witness for an unrefuted field")
    report["counterexamples_tried"] = len(cases) if status[0] == "unknown" else number
    return report
