"""Read the native formula dialect and lower audited business coordinates to the whole referee."""

from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import os
import subprocess
from pathlib import Path
import re

from . import general_terms, native_finite, native_symbolic, native_case, native_kernel
from syntax import preflight

ROLES = json.loads(Path(__file__).with_name("native_roles.json").read_bytes())
MEMBERSHIP = {"sumIn": "sum", "allIn": "all", "someIn": "some"}


class NeedsBinding(ValueError):
    pass


def inventory(doc):
    declarations = preflight(doc, native=True)
    for sym in doc["symbols"]:
        if not {"kind", "sort", "axes"} <= sym.keys():
            raise ValueError("原生入口需显式声明字段类别、类型和索引。")
    groups = Counter(r["kind"] for r in doc["formulas"])
    ops = Counter()
    fields = set()

    def walk(term):
        if not isinstance(term, list) or not term:
            return
        op = term[0]
        if isinstance(op, str):
            ops[op] += 1
            if op == "at":
                fields.add(term[1])
        for child in term[1:]:
            walk(child)

    for row in doc["formulas"]:
        walk(row["expr"])
    return dict(
        dialect="formula-meaning-1/native",
        axes=len(doc["axes"]),
        symbols=len(declarations),
        input_rows=groups["input"],
        constraint_rows=groups["constraint"],
        objectives=groups["objective"],
        operators=dict(sorted(ops.items())),
        referenced_symbols=sorted(fields),
    )


def reference_sense(pid, folder):
    # Only a literal direction from the model implementation is usable. A TeX
    # min/max inside a constraint or inside an objective is not a direction.
    import judge
    import re

    pilot = Path(judge.__file__).resolve().parents[1] / pid / "Reference.lean"
    for src in (folder / "lean" / "WholeReference.lean", pilot):
        if not src.is_file():
            continue
        code = general_terms._no_comments(src.read_text(encoding="utf-8-sig"))
        matches = re.findall(r"^\s*sense\s*:=\s*\.(min|max)\s*$", code, re.M)
        if len(set(matches)) == 1:
            return matches[0], src.name
    return None, None


def lower(pid, original):
    schema = ROLES[pid]
    if pid == "P0210":
        from .native_dispatch import to_scalar

        return to_scalar(original, schema)
    doc = deepcopy(original)
    axes = doc["axes"]

    def role(axis):
        label = axes[axis]
        bound = schema["axes"].get(label)
        if bound is None and label in schema["axes"].values():
            bound = label
        if bound is None:
            raise NeedsBinding("轴的含义尚未唯一绑定：" + label)
        return bound

    names = {k: role(k) for k in axes}
    if len(set(names.values())) != len(names):
        raise NeedsBinding("两个本地轴指向同一业务轴")
    symbols = doc["symbols"]
    known = {s["id"] for s in symbols}
    for sym in symbols:
        field = schema["fields"].get(sym["meaning"])
        if not field or sym["kind"] != field["kind"] or sym["sort"] != field["sort"]:
            raise NeedsBinding("字段含义或类型尚未绑定：" + sym["id"])
        signature = [names[x] for x in sym["axes"]]
        if sorted(signature) != sorted(field["axes"]):
            raise NeedsBinding("字段维度不符：" + sym["id"])
        if "quote" in sym:
            raise NeedsBinding("需按实际输入题面核对引文")
        sym["meaning"] = field["meaning"]
    reverse = {v: k for k, v in names.items()}
    membership = {}
    for index, sub in enumerate(schema["subsets"]):
        if any(a not in reverse for a in [sub["axis"], sub["parent"], *sub["axes"]]):
            raise NeedsBinding("未声明用于子集的业务轴")
        key = f"nativeSetMember{index}"
        while key in known:
            key += "_"
        known.add(key)
        sa = [reverse[k] for k in sub["axes"]]
        membership[(reverse[sub["axis"]], reverse[sub["parent"]])] = (key, sa)
        symbols.append(
            dict(id=key, axes=sa, kind="input", sort="bool", meaning=sub["meaning"])
        )
    doc["axes"] = names

    def tree(expr, env):
        if not isinstance(expr, list):
            return expr
        op, *args = expr
        if op in MEMBERSHIP:
            var, axis, parent, body = args
            if (
                not isinstance(parent, str)
                or (axis, env.get(parent)) not in membership
                or parent == var
            ):
                raise NeedsBinding("缺少唯一的有类型的父子集合关系")
            field, order = membership[axis, env[parent]]
            indexes = {axis: var, env[parent]: parent}
            guard = ["eq", ["at", field, *[indexes[a] for a in order]], ["bool", True]]
            subexpr = tree(body, {**env, var: axis})
            if op == "sumIn":
                value = ["if", guard, subexpr, 0]
            elif op == "allIn":
                value = ["implies", guard, subexpr]
            else:
                value = guard if subexpr == ["true"] else ["and", guard, subexpr]
            return [MEMBERSHIP[op], var, axis, value]
        if op in ("sum", "all", "some", "prod"):
            v, axis, body = args
            return [op, v, axis, tree(body, {**env, v: axis})]
        if (
            op == "ge"
            and len(args) == 2
            and args[1] == 1
            and isinstance(args[0], list)
            and len(args[0]) == 2
            and args[0][0] == "size"
        ):
            v = "nativeNonempty"
            while v in env:
                v += "_"
            return ["some", v, args[0][1], ["true"]]
        return [op, *[tree(a, env) for a in args]]

    for row in doc["formulas"]:
        if "quote" in row:
            raise NeedsBinding("需按实际输入题面核对引文")
        row["expr"] = tree(row["expr"], {})
    return doc


def inspect(pid, raw, folder, previous, lean=None, validate_only=False):
    import judge
    from . import only_registered

    doc = judge.unpack(raw)
    summary = inventory(doc)
    if any("quote" in item for item in [*doc["symbols"], *doc["formulas"]]):
        statement = (
            folder / "problem_description/without_symbols/problem_statement_plain_CN.md"
        ).read_text(encoding="utf-8-sig")
        if any(
            item["quote"] not in statement
            for item in [*doc["symbols"], *doc["formulas"]]
            if "quote" in item
        ):
            return dict(
                previous,
                stage="native-needs-proof",
                reason="原稿引文需要核对。",
                native=summary,
            )
    receipt = dict(previous, native=summary)
    receipt.pop("submission_feedback", None)
    receipt.pop("reason", None)
    if validate_only:
        return dict(receipt, stage="valid-syntax", format="formula-meaning-1")
    expected, source = reference_sense(pid, folder)
    evidence = dict(
        summary,
        submitted_sense=doc["sense"],
        reference_sense=expected,
        sense_basis=source,
    )
    try:
        evidence["finite_diagnostics"] = native_case.diagnostic_cases(doc, preflight)
    except (ValueError, KeyError, TypeError, IndexError, ArithmeticError) as exc:
        evidence["finite_diagnostic_limit"] = str(exc)[:300]
    receipt["native"] = evidence
    from . import native_pattern

    if pid == "P0095" or pid in native_pattern.PROFILES:
        if pid == "P0095":
            from . import native_assortment as transfer_check
        else:
            transfer_check = native_pattern
        try:
            transfer = transfer_check.check(pid, doc, folder, lean)
        except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.TimeoutExpired) as exc:
            evidence["dependent_transfer_diagnostic"] = str(exc)[:400]
        else:
            if transfer:
                return {**receipt, **transfer}
    from . import native_domain
    try:
        domain_receipt = native_domain.check(pid, doc, folder, lean)
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.TimeoutExpired) as exc:
        evidence["input_witness_diagnostic"] = str(exc)[:400]
    else:
        if domain_receipt is not None:
            return {**receipt, **domain_receipt}
    if pid in native_kernel.PROFILES:
        from subprocess import TimeoutExpired
        try:
            certificate = native_kernel.check(pid, doc, folder, lean)
        except (ValueError, TimeoutExpired) as error:
            # Failed proof search may be followed by another sound backend.
            # Diagnostic text is retained independently of the mathematical grade.
            evidence["native_kernel_diagnostic"] = str(error)[:1000]
        else:
            return {**receipt, **certificate}
    if pid in native_symbolic.SIGNATURES:
        proof = native_symbolic.match(pid, doc, folder)
        if proof:
            return {**receipt, **proof}
    if pid in native_finite.FIXTURES:
        different = native_finite.refute(pid, doc, folder)
        if different:
            return {**receipt, **different}
    if pid not in ROLES and os.getenv("RCO_NATIVE_DIRECTION_AUDIT") == "1":
        from . import native_direction
        try:
            evidence["lean_direction"] = native_direction.verify(pid, folder, doc["sense"], lean)
        except (ValueError, subprocess.TimeoutExpired, OSError, native_direction.basis.pilot.grade.MathlibUnavailable) as exc:
            evidence["lean_direction"] = {"result":"unavailable","diagnostic":str(exc)[:350]}
    if pid not in ROLES:
        contract = general_terms.contract(pid, folder)

        def tag(s):
            return re.sub(r"[^\w]+|_", "", s.casefold())

        public = contract["fields"]
        suggestions = {}
        for sym in doc["symbols"]:
            names = {tag(sym["id"]), tag(sym["meaning"])}
            hits = [
                key
                for key, f in public.items()
                if names & {tag(v) for v in [f["name"], *f.get("aliases", [])]}
            ]
            if hits:
                suggestions[sym["id"]] = sorted(hits)
        evidence["coordinate_review"] = {
            "public_observation": contract.get("observation", {}).get("type"),
            "literal_name_candidates": suggestions,
            "without_literal_name": [
                s["id"] for s in doc["symbols"] if s["id"] not in suggestions
            ],
            "typed_maps_required": [
                "input domain",
                "feasible business plan in each direction",
                "objective",
            ],
            "conditional_index_operators": [
                key for key in summary["operators"] if key in MEMBERSHIP
            ],
        }
        return dict(
            receipt,
            stage="native-needs-proof",
            whole="not-graded",
            reason="原始输入谓词、可行域和目标已读取。仍需公开业务坐标上的整模证明或反例。",
            previous_stage=previous["stage"],
        )
    try:
        lowered = lower(pid, doc)
        data = json.dumps(lowered, ensure_ascii=False, allow_nan=False).encode()
        preflight(lowered, native=pid == "P0210")
    except (NeedsBinding, ValueError) as exc:
        return dict(receipt, stage="native-needs-proof", reason=str(exc))
    result = only_registered.evaluate(pid, data, lean)
    receipt.pop("reason", None)
    receipt.pop("submission_feedback", None)
    return dict(
        receipt,
        **{
            k: v for k, v in result.items() if k not in ("submission_sha256", "problem")
        },
        submission_sha256=sha256(raw).hexdigest(),
        translated_sha256=sha256(data).hexdigest(),
        translated_result=result,
    )
