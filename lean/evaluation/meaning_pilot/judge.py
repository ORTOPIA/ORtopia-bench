"""Evaluate a submitted model against the selected whole-model reference."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import shutil
import sys
import unicodedata

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import grade
import alignment
import ast_frontend as ast
import formula_audit as audit
import mapping_feedback
import pairing
import symbol_matching
from symbol_matching import Unmapped
from syntax import Invalid, preflight

VOCAB = json.loads((HERE / "vocab.json").read_bytes())
PROFILES = json.loads((HERE / "profiles.json").read_bytes())
ANCHORS = json.loads((HERE / "symbol_quotes.json").read_bytes())
SORT = {"number": "p.num.R", "bool": "Bool", "prop": "Prop"}


def role_id(field):
    return re.sub(r"[A-Z]", lambda m: "-" + m[0].lower(), field)


def register():
    for pid, p in PROFILES.items():
        alignment.AXIS.update({key: key for key in p["axes"]})
        alignment.ROLES[pid] = {
            role_id(f["field"]): alignment.Role(
                f["field"], f["group"], tuple(f["axes"]), "value", ast.SORTS[f["sort"]]
            )
            for f in p["fields"]
        }
        grade.ROWS[pid] = [r["name"] for r in p["formulas"] if r["name"] != "objective"] + ["extra"]
        grade.DETAIL[pid] = "See the certified witness in Probe.lean."
        audit.FORMULAS[pid] = [
            (r["name"], r["name"], r["line"], r["meaning"]) for r in p["formulas"]
        ]
        audit.INPUTS[pid] = [i["meaning"] for i in p["inputs"]]
        audit.REFERENCE_PARTS[pid, "accepts"] = [i["lean"] for i in p["inputs"]]


register()


def words(value):
    if not isinstance(value, str) or not value.strip() or len(value) > 1600:
        raise Invalid("需要非空的文本含义或标识")
    return value.strip()


def normalize(value):
    return re.sub(r"\s+", "", unicodedata.normalize("NFKC", words(value)).casefold()).strip(
        "。.;；"
    )


def aliases(pid):
    roles = alignment.ROLES[pid]
    axes = {a for role in roles.values() for a in role.axes}
    if pid in PROFILES:
        p = PROFILES[pid]
        names = {role_id(f["field"]): f["meaning"] for f in p["fields"]}
        axis = p["axes"]
    else:
        names = VOCAB["symbols"][pid]
        axis = VOCAB["axes"]
    return {a: axis[a].split("|") for a in axes}, {k: v.split("|") for k, v in names.items()}


def candidates(meaning, entries):
    key = normalize(meaning)
    # Remove only presentation wrappers. Keep negation, qualifiers and numbers.
    key = re.sub(
        r"^(?:该符号表示|该变量表示|该参数表示|这个量表示|该集合表示|本公式要求|本条约束要求|这里要求)",
        "",
        key,
        count=1,
    )
    return {
        target for target, phrases in entries.items() if any(normalize(p) == key for p in phrases)
    }


def one(meaning, entries, kind):
    hits = candidates(meaning, entries)
    if len(hits) != 1:
        raise Unmapped(f"{kind}含义无法唯一定位：{meaning!r}，命中 {sorted(hits)}")
    return next(iter(hits))


def unpack(raw):
    if len(raw) > 128000:
        raise Invalid("提交超出 128000 字节")
    source = raw.decode("utf-8-sig").strip()
    wrapped = re.fullmatch(r"\x60{3}(?:json)?\s*\n(.*?)\n\x60{3}", source, re.S | re.I)
    try:
        doc = json.loads(wrapped[1] if wrapped else source, object_pairs_hook=ast.unique_keys)
        # JSON escape sequences can introduce unpaired surrogates after the initial UTF-8 decode.
        # Receipts and clarification tokens must have the same valid Unicode representation.
        json.dumps(doc, ensure_ascii=False, allow_nan=False).encode("utf-8")
        return doc
    except ValueError as error:
        raise Invalid(str(error).encode("utf-8", errors="backslashreplace").decode("utf-8")) from error


def conjunction(rows):
    if not rows:
        return ["true"]
    return rows[0] if len(rows) == 1 else ["and", *rows]


def align(pid, doc, trace, *, whole_only=False):
    declarations = preflight(doc)
    axes, symbols = aliases(pid)
    statement = (
        grade.problem_dirs()[pid]
        / "problem_description/without_symbols/problem_statement_plain_CN.md"
    ).read_text(encoding="utf-8-sig")
    for item in [*declarations, *doc["formulas"]]:
        if "quote" in item and item["quote"] not in statement:
            raise Invalid(f"{item['id']} 的 quote 无法在该题无符号原文中找到")
    axis_map = trace["axes"]
    axis_issues = []
    names_by_axis = defaultdict(list)
    for local, meaning in doc["axes"].items():
        hits = candidates(meaning, axes)
        if len(hits) != 1:
            axis_issues.append(mapping_feedback.axis_item(local, meaning, "unresolved-axis"))
            continue
        target = next(iter(hits))
        axis_map[local] = target
        names_by_axis[target].append(local)
    for names in names_by_axis.values():
        if len(names) > 1:
            axis_issues.extend(mapping_feedback.axis_item(k, doc["axes"][k], "duplicate-axis") for k in names)
    if axis_issues:
        raise mapping_feedback.Clarification(axis_issues)
    fields = []
    renamed = {}
    bindings = symbol_matching.resolve(declarations, axis_map, alignment.ROLES[pid], symbols, axes,
                                      ANCHORS.get(pid, {}), SORT, trace, normalize, candidates)
    for idx, decl in enumerate(declarations):
        local = decl["id"]
        order = [axis_map[a] for a in decl["axes"]]
        role = bindings[local]
        quote = decl.get("quote")
        evidence = trace["symbol_matching"]["symbols"][local]
        basis = "statement-quote" if quote else evidence["meaning_evidence"][role]["basis"]
        if len(evidence["eligible"]) > 1:
            basis = "global-matching"
        safe = "v" + str(idx)
        renamed[local] = safe
        r = alignment.ROLES[pid][role]
        trace["symbols"][local] = {
            "meaning": decl["meaning"],
            "reference": role,
            "axis_order": order,
            "internal": safe,
            "basis": basis,
            **({"quote": quote} if quote else {}),
        }
        fields.append(
            dict(
                name=safe,
                axes=order,
                group=r.group,
                unit=r.unit,
                sort="scalar" if decl["sort"] == "number" else decl["sort"],
                role=role,
            )
        )

    def convert(tree, env):
        if type(tree) is int:
            return tree
        op, *args = tree
        if op == "at":
            return [op, renamed[args[0]], *(env[i] for i in args[1:])]
        if op in ast.BINDERS:
            key = words(args[0])
            fresh = "i" + str(len(env)) if key not in env else env[key]
            return [op, fresh, axis_map[args[1]], convert(args[2], {**env, key: fresh})]
        if op == "bool":
            return tree
        return [op, *(convert(a, env) for a in args)]

    if whole_only:
        # Business coordinates are shared. Constraints may be split, joined or
        # reordered freely, so this route performs no reference-row matching.
        return fields, {row["id"]: convert(row["expr"], {}) for row in doc["formulas"]}

    rows = audit.FORMULAS[pid]
    row_lookup = {k: (field, desc) for k, field, _, desc in rows}
    row_aliases = {
        k: [desc, *VOCAB["row_aliases"].get(pid, {}).get(k, [])]
        for k, (field, desc) in row_lookup.items()
        if field != "objective"
    }
    input_aliases = {f"input-{i}": [label] for i, label in enumerate(audit.INPUTS[pid], 1)}
    expressions = {}
    row_issues = []
    for i, row in enumerate(doc["formulas"]):
        kind = row["kind"]
        expr = convert(row["expr"], {})
        basis = "kind" if kind == "objective" else "meaning"
        if kind == "objective":
            tag = next(k for k, (field, _) in row_lookup.items() if field == "objective")
            field = "objective"
        else:
            entries = input_aliases if kind == "input" else row_aliases
            hits = candidates(row["meaning"], entries)
            if "quote" in row:
                evidence = candidates(row["quote"], entries)
                if hits and evidence and hits != evidence:
                    row_issues.append(mapping_feedback.formula_item(i, row, "formula-quote-conflict"))
                    continue
                if not hits and evidence:
                    basis = "statement-quote"
                hits = hits or evidence
            if len(hits) > 1:
                row_issues.append(mapping_feedback.formula_item(i, row, "ambiguous-formula"))
                continue
            tag = next(iter(hits), None)
            field = "accepts" if kind == "input" else row_lookup[tag][0] if tag else "extra"
        trace["formulas"][row["id"]] = {
            "kind": kind,
            "meaning": row["meaning"],
            "reference_id": tag,
            "field": field,
            "basis": basis if tag else "unpaired",
            **({"quote": row["quote"]} if "quote" in row else {}),
        }
        expressions[row["id"]] = expr
    if row_issues:
        raise mapping_feedback.Clarification(row_issues)
    return fields, expressions


def pack(pid, sense, fields, expressions, trace):
    groups = defaultdict(list)
    for key, expr in expressions.items():
        groups[trace["formulas"][key]["field"]].append(expr)
    formulas = {field: conjunction(groups[field]) for field in ["accepts", *grade.ROWS[pid]]}
    formulas["objective"] = groups["objective"][0]
    for field, expressions in groups.items():
        local_rows = [v for v in trace["formulas"].values() if v["field"] == field]
        for i, (expr, record) in enumerate(zip(expressions, local_rows, strict=True)):
            prefix = [field, i + 1] if len(local_rows) > 1 else [field]
            record["candidate_paths"] = [prefix + list(path) for path, _ in ast.conjuncts(expr)]
    return dict(
        format="rco-ast-1", problem=pid, sense=sense, fields=fields, formulas=formulas
    )


def shorthand_problems():
    from whole import submit
    return set(grade.ROWS) | set(submit.PROFILES)


def problem_folders():
    from whole.basis import rows
    return rows.problem_dirs()


def supported_problems():
    return set(problem_folders())


def problem_status(pid, folder):
    from whole import basis
    status = basis.readiness(pid, folder, shorthand_problems())
    # A syntactically valid shorthand needs a registered symbol-to-model
    # compiler for this problem. The whole-model registry already checks this.
    accepted = list(status["submission_formats"])
    if pid == "P0468":
        from unified import queue40
        accepted.append(queue40.VERSION)
    return dict(status, accepted_input_formats=accepted, criterion="lean-plan-1", scope="reference-only",
                input_precheck_scored=False)


def validate_shorthand(pid, raw):
    if pid not in shorthand_problems():
        return {"stage": "invalid-submission", "problem": pid,
                "reason": "本题没有简写公式的坐标映射，请使用 whole-model-1。"}
    if pid not in grade.ROWS:
        from whole import submit
        return submit.validate(pid, raw)
    try:
        preflight(unpack(raw))
    except (ValueError, RecursionError):
        # Extended native syntax can be valid even if the pilot compiler has no mapping.
        from whole import submit
        return submit.validate(pid, raw)
    return {"stage": "valid-syntax", "problem": pid}


def public_contract(pid):
    from whole import general_terms
    folder = problem_folders()[pid]
    status = problem_status(pid, folder)
    if not status["whole_model_grading"]:
        raise ValueError(status["reason"])
    coordinates = general_terms.contract(pid, folder)
    if pid == "P0468":
        from unified import queue40
        coordinates = dict(coordinates, alternative_coordinates=queue40.schema())
    return dict(status, coordinates=coordinates)


def validate_submission(pid, raw):
    from whole import public_model
    return public_model.dispatch(pid, raw, validate_only=True)


def evaluate(pid, raw, lean, *, after_clarification=False):
    from whole import public_model
    return public_model.dispatch(pid, raw, lean)


def evaluate_strict(pid, raw, lean, *, after_clarification=False):
    """Compatibility entry point for the registered formula compiler."""
    from whole import graph_formula
    return graph_formula.evaluate(pid, raw, lean)


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("problem", choices=sorted(problem_folders()))
    arg.add_argument("submission", type=Path, nargs="?")
    arg.add_argument("--contract", action="store_true", help="Print the public coordinates and available formats")
    arg.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    arg.add_argument("--out", type=Path)
    arg.add_argument(
        "--validate-only",
        action="store_true",
        help="Check public syntax, scope and sorts without running Lean",
    )
    a = arg.parse_args()
    if a.contract:
        report = public_contract(a.problem)
    else:
        if a.submission is None:
            arg.error("provide a submission file or use --contract")
        with a.submission.open("rb") as f:
            raw = f.read(128001)
        if a.validate_only:
            report = validate_submission(a.problem, raw)
        else:
            try:
                report = evaluate(a.problem, raw, a.lean)
            except grade.MathlibUnavailable as error:
                arg.exit(2, f"{error}\n")
    data = (json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode()
    if a.out:
        a.out.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
