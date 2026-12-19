"""Pair unlabelled predicates using audited Lean equivalences under frozen symbol bindings."""

from collections import defaultdict
from subprocess import TimeoutExpired

import alignment
import ast_frontend as ast
import formula_audit as audit
from grade import row_arithmetic


def plan(pid, rows):
    slots = defaultdict(list)
    for tag, field, _, _ in audit.FORMULAS[pid]:
        if field != "objective":
            slots[field].append(tag)
    slots["accepts"] = [f"input-{i + 1}" for i in range(len(audit.INPUTS[pid]))]
    claimed = {info["reference_id"] for info in rows.values()}
    groups = []
    for kind in ("input", "constraint"):
        unknown = [key for key, r in rows.items() if r["kind"] == kind and not r["reference_id"]]
        targets = [(tag, field, i) for field, tags in slots.items()
                   if (field == "accepts") == (kind == "input")
                   for i, tag in enumerate(tags) if tag not in claimed]
        if unknown and targets:
            groups.append((kind, unknown, targets))
    return groups


def forced_matches(matrix):
    """Only keep edges occurring in every maximum matching of the certified graph."""
    matching = audit.match_equivalent(matrix)
    forced = {}
    for row, col in matching.items():
        matrix[row][col] = "unknown"
        if len(audit.match_equivalent(matrix)) < len(matching):
            forced[row] = col
        matrix[row][col] = "equivalent"
    return forced


def prove(pid, fields, expressions, groups, lean, build):
    fields_by_name = {f["name"]: f for f in fields}
    axes = {a for r in alignment.ROLES[pid].values() for a in r.axes}
    compile_term = ast.expression_compiler(fields_by_name, axes)
    pairs, log = [], {}
    for kind, local, targets in groups:
        is_input = kind == "input"
        bind = "(p : Parameter) (d : Data p)" + ("" if is_input else " (x : Decision p)")
        args = "p d" + ("" if is_input else " x")
        args_model = "d" + ("" if is_input else " x")
        options = ["open Contract Pilot", "set_option linter.unusedVariables false", "set_option autoImplicit false"]
        if pid == "P0411":
            options.append("set_option linter.unreachableTactic false")
        commands = ["import Candidate", "import Probe", *options]
        transport = "let d := Align.toSubmittedData p d; "
        if not is_input:
            transport += "let x := Align.toSubmittedDecision p x; "
        for i, key in enumerate(local):
            term = compile_term(expressions[key], {}, is_input, "prop")[1]
            commands.append(f"def submitted_{i} {bind} : Prop := {transport}ModelAST.eval p.num {term}")
        joins = []
        for j, (_, field, index) in enumerate(targets):
            fragments = audit.REFERENCE_PARTS.get((pid, field))
            full = f"(Reference.model p).{field} {args_model}"
            body = fragments[index] if fragments else full
            commands.append(f"def standard_{j} {bind} : Prop := {body}")
            if fragments and f"cover_{field}" not in joins:
                name = f"cover_{field}"
                conjunction = " ∧ ".join(f"({fragment})" for fragment in fragments)
                commands.append(f"theorem {name} {bind} : ({full}) ↔ ({conjunction}) := by "
                                "first | rfl | solve | simp [Reference.model, and_assoc, and_comm, and_left_comm]")
                joins.append(name)
        simplifiers = "Reference.model, ModelAST.eval, Align.toSubmittedData, Align.toSubmittedDecision"
        def proof_entries():
            for i in range(len(local)):
                for j, (_, field, _) in enumerate(targets):
                    name = f"edge_{i}_{j}"
                    yield name, "\n".join([
                        f"def {name} : Finding (∀ {bind}, submitted_{i} {args} ↔ standard_{j} {args}) := by",
                        "  first", "  | apply Finding.equivalent", "    intro p", "    repeat intro",
                        f"    first | rfl | exact forall_comm | solve | simp [submitted_{i}, standard_{j}, "
                        f"{simplifiers}{row_arithmetic(pid, field)}, and_assoc, and_comm, and_left_comm]",
                        "  | exact .unknown"])
        # Keep each Lean process bounded. Audit all proofs before committing any pairing.
        measured = {}
        try:
            for batch in audit.proof_batches(proof_entries()):
                # Compile the shared predicates once when the comparisons span batches.
                module = "Pairing" + kind.title() if not measured and len(batch) < len(local) * len(targets) else None
                measured.update(audit.run_part_checks(lean, build, commands, batch, joins, module=module))
                if module:
                    commands, joins = [f"import {module}", *options], []
        except (TimeoutExpired, ValueError) as error:
            if isinstance(error, ValueError) and "(deterministic) timeout" not in str(error):
                raise
            log[kind] = {"status": "proof-search-timeout", "completed": len(measured),
                         "submitted_ids": local, "reference_ids": [t[0] for t in targets]}
            continue
        matrix = [[measured[f"edge_{i}_{j}"] for j in range(len(targets))] for i in range(len(local))]
        matched = forced_matches(matrix)
        for i, j in matched.items():
            tag, field, _ = targets[j]
            pairs.append((local[i], tag, field))
        log[kind] = {
            "tested": len(measured),
            "reference_ids": [t[0] for t in targets],
            "rows": {key: {"proved": [t[0] for j, t in enumerate(targets) if matrix[i][j] == "equivalent"],
                           "selected": targets[matched[i]][0] if i in matched else None}
                     for i, key in enumerate(local)},
        }
    return pairs, log
