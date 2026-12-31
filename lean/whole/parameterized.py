"""Type-check open mathematical models against the public default types.

The extra values are universally supplied arguments, never chosen by a solver.
This module does not install an evaluator or claim that a model is equivalent.
"""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile


import proof_limits
from whole import basis, general_kernel as kernel, general_terms as gt, meanings


def _digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _require(test, message):
    if not test:
        raise ValueError(message)


def _bindings(proposed, public):
    """Resolve paths only from the regenerated, pinned schema."""
    _require(isinstance(proposed, dict), "bindings must be a JSON object")
    fields = public["fields"]
    normal = {}
    exact = {}
    for alias, claim in proposed.items():
        if isinstance(claim, dict) and set(claim) == {"meaning"}:
            claim = claim["meaning"]
        _require(isinstance(claim, str), "Use an English field meaning or exact field path")
        if claim in fields:
            exact[alias] = claim
            claim = fields[claim]["meaning"]
        normal[alias] = {"meaning": claim}
    return normal, exact


def _compile(pid, doc):
    _require(isinstance(pid, str) and re.fullmatch(r"P[0-9]{4}", pid), "Invalid problem ID")
    import evaluate
    public = evaluate.schema_for(pid, "default")
    _require(public["problem"] == pid, "Public schema mismatch")
    schema = json.dumps(public, sort_keys=True, ensure_ascii=False).encode()
    encoded = json.dumps(doc, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode()
    doc = json.loads(encoded)
    required = {"version", "sense", "bindings", "roots", "axes", "formulas", "extras"}
    _require(isinstance(doc, dict) and required <= doc.keys() <= required | {"raw_type", "value_type", "observe", "observe_type"},
             "Missing or unexpected parameterized-math-1 fields")
    _require(doc["version"] == "parameterized-math-1", "Expected parameterized-math-1")
    _require(doc["sense"] in ("min", "max"), "Expected sense min or max")
    normal, exact = _bindings(doc["bindings"], public)
    meanings.check_whole({**doc, "bindings": normal})
    gt._formula_sections(doc["formulas"])
    c = gt.Compiler(public, {**normal, **exact}, annotations={"axes": doc["axes"], "roots": doc["roots"]})
    for alias, path in c.mapping.items():
        _require(normal[alias]["meaning"] == public["fields"][path]["meaning"],
                 "Use the exact published English meaning or path for " + alias)

    # No model-provided name or label becomes a Lean identifier. Each type
    # sees only public p and d and the earlier, already bound extra arguments.
    inputs = {"parameter", "input"}
    env, extra_names, params = {}, [], []
    _require(isinstance(doc["extras"], list) and len(doc["extras"]) <= 512,
             "extras must be an array of at most 512 entries")
    for j, item in enumerate(doc["extras"]):
        _require(isinstance(item, dict) and set(item) == {"name", "type", "meaning"},
                 f"extras[{j}] needs name, type and meaning")
        name = gt._label(item["name"])
        _require(name not in env, "Duplicate extra " + name)
        meanings.description(item["meaning"], f"extras[{j}].meaning")
        typ = c.typ(item["type"], env, inputs)
        arg = "freeArg" + str(j)
        params.append(f"({arg} : {typ})")
        env[name] = arg
        env[("binder", arg)] = item["type"]
        extra_names.append(name)

    raw_type = c.typ(doc.get("raw_type", "Plan"), env, inputs)
    value_type = c.typ(doc.get("value_type", "Real"), env, inputs)
    _require("observe" in doc or "observe_type" not in doc, "Missing observation")
    target = doc.get("observe_type", "Plan" if "observe" in doc else doc.get("raw_type", "Plan"))
    observation_type = c.typ(target, env, inputs)
    observation = c.expr(doc.get("observe", ["raw"]), env, set(gt.ROOTS))
    groups = {"input": [], "constraint": [], "objective": []}
    for i, row in enumerate(doc["formulas"]):
        kind = row["kind"]
        try:
            term = c.expr(row["expr"], env, inputs if kind == "input" else set(gt.ROOTS))
        except ValueError as exc:
            raise ValueError(f"formulas[{i}] {kind}: {exc}") from exc
        groups[kind].append((i, term))
    data = dict(problem=pid, format=doc["version"], interface="default", scoring=False,
                submission_sha256=_digest(encoded), schema_sha256=_digest(schema), sense=doc["sense"],
                extras=extra_names, extra_count=len(extra_names), bindings=c.mapping,
                formula_counts={kind: len(items) for kind, items in groups.items()})
    data.update(public_plan=(target == "Plan"), declared_observation=target)
    return data, c, params, raw_type, value_type, groups, observation_type, observation


def validate(pid, doc):
    """Validate only the expression grammar, public field bindings and scopes."""
    data, *_ = _compile(pid, doc)
    return dict(data, stage="parameter-syntax")


def _module(compilation, interface):
    data, c, params, raw_type, value_type, groups, observation_type, observation = compilation
    module, param, inp, plan, val, rules = interface
    modules = dict.fromkeys([module, "Pilot", "Reformulation", "GraphTransfer", *sorted(c.imports)])
    lines = ["import " + name for name in modules]
    lines.extend(kernel.OPTIONS.splitlines())
    if "Mathlib.Algebra.BigOperators.Fin" in modules:
        lines.append("open scoped BigOperators")
    lines += [f"abbrev GParam := {param}", f"abbrev GInput := {inp}", f"abbrev GPlan := {plan}",
              f"abbrev GValue (p : GParam) := {val}"]
    names = []
    # The DSL sometimes totalizes an index-zero access. Preserve its public
    # nonemptiness obligations and include the resulting proofs in the audit.
    guards = kernel._domain_guards({"nonempty_indices": sorted(c.nonempty_indices)}, rules)
    for j, guard in enumerate(guards.splitlines()):
        _require(guard.startswith("example "), "Unexpected domain guard from the pinned compiler")
        name = "paramBound_" + str(j)
        lines.append(guard.replace("example ", "theorem " + name + " ", 1))
        names.append(name)

    header = " ".join(["(p : GParam)", "(d : GInput p)", *params])
    row_lines = {}
    for kind, name in (("input", "externalInputs"), ("constraint", "feasibleRows"),
                       ("objective", "modelValue")):
        if not groups[kind]:
            continue
        binders = header if kind == "input" else header + f" (x : {raw_type})"
        result = value_type if kind == "objective" else "Prop"
        lines.append(f"def {name} {binders} : {result} :=")
        for n, (i, term) in enumerate(groups[kind]):
            row_lines[str(len(lines) + 1)] = i
            lines.append(("  " if not n else "  ∧ ") + "(" + term + ")")
        names.append(name)
    args = " ".join(["p", "d"] + ["freeArg"+str(j) for j in range(len(params))])
    _require(groups["constraint"], "No submitted feasibility constraints")
    lines.append(f"def observed {header} (x : {raw_type}) : {observation_type} := {observation}")
    names.append("observed")
    # The free inputs precede decisions. No feasible lift may change them.
    lines.append(f"def submittedPairs {header} (y : {observation_type}) (v : {value_type}) : Prop :=")
    lines.append(f"  ∃ x : {raw_type}, feasibleRows {args} x ∧ observed {args} x = y ∧ modelValue {args} x = v")
    names.append("submittedPairs")
    # A comparison obligation is data, never a proof of the comparison.
    # If the submitted observable is private, don't coerce it to a public one.
    if data["public_plan"] and len(rules) == 1 and data.get("compare_public"):
        gold = next(iter(rules.values()))
        lines.append(f"def samePairs {header} : Prop :=")
        lines.append(f"  ({gold}).accepts d → (({gold}).sense = ModelJudge.Sense.{data['sense']} ∧")
        lines.append(f"    ∀ y : GPlan p, ∀ v : GValue p, (submittedPairs {args} y v ↔")
        lines.append(f"     ∃ x : ({gold}).Raw d, ({gold}).feasible d x ∧ ({gold}).observe d x = y ∧ ({gold}).value d x = v))")
        names.append("samePairs")
    lines.append("end")
    lines.extend("#print axioms " + name for name in names)
    return ("\n".join(lines) + "\n").encode(), names, row_lines


def check(pid, doc, outdir: Path, *, lean, cache, compare_public=False):
    """Elaborate every supplied row on N1. Raise on any failure, including an incomplete audit."""
    compilation = _compile(pid, doc)
    data = compilation[0]
    outdir = Path(outdir).resolve()
    outdir.mkdir(parents=True, exist_ok=True)
    data["compare_public"] = bool(compare_public)
    folder = basis.rows.problem_dirs()[pid]
    state = basis.binding(pid, folder)
    with proof_limits.proof_window(), tempfile.TemporaryDirectory(dir=outdir, prefix="open-") as temp:
        work = Path(temp)
        common = kernel._core(lean, Path(cache))
        for path in kernel.CORE:
            name = path.with_suffix(".olean").name
            shutil.copyfile(common / name, work / name)
        interface = kernel._prepare(pid, folder, lean, work, state)
        refs = {f.name: _digest(f.read_bytes()) for f in sorted(work.glob("*.lean"))
                if f.name not in {path.name for path in kernel.CORE}}
        source, names, row_lines = _module(compilation, interface)
        src = work / "Parameterized.lean"
        src.write_bytes(source)
        (outdir / src.name).write_bytes(source)
        runtime = basis.with_mathlib(lean)
        try:
            log = basis.rows.run_lean(runtime, work, ["-o", "Parameterized.olean", src.name])
        except ValueError as error:
            msg = str(error)
            (outdir / "parameter-errors.log").write_text(msg, encoding="utf8")
            loc = re.search(r"Parameterized\.lean:(\d+):\d+: error:", msg)
            if loc and loc[1] in row_lines:
                raise ValueError(f"formulas[{row_lines[loc[1]]}]: {msg}") from error
            raise
        (outdir / "parameter-audit.log").write_text(log, encoding="utf8")
        basis.rows.audit(log, names)
        result = dict(data, stage="typed-parameters", source_sha256=_digest(source),
                      audit_sha256=_digest(log.encode()), audited_declarations=names,
                      reference_modules=refs, public_pair_obligation="samePairs" in names,
                      source_lines_to_formula_index=row_lines, proof_timeout_seconds=proof_limits.PROOF_SECONDS)
        if result["public_pair_obligation"]:
            from whole import family_proofs
            separation = family_proofs.attempt(work, outdir, runtime, names)
            if separation is not None:
                result["family_evidence"] = separation
        # Check admitted parameter extensions separately from the original grade.
        from whole import strict_extension
        checked = strict_extension.certify(work, outdir, runtime, result)
        if checked is not None:
            result["strict_extension"] = checked
            from whole import strict_obstruction
            obstruction = strict_obstruction.check(work, outdir, runtime, result, checked)
            if obstruction is not None:
                result["strict_obstruction"] = obstruction
        from whole import scope_audit
        local = scope_audit.inspect(work, runtime, "Parameterized")
        if local is not None:
            result["scope_evidence"] = local
        (outdir / "parameter-audit.json").write_text(
            json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
        return result
