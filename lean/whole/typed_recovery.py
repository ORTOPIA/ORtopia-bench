"""Conservative candidate rewrites for ill-typed whole-model-1 submissions.

    candidate, changes = recover(original, errors=diagnostic, schema=public_schema)

No I/O, prover calls or reference answers. Keep original and diagnostic. Write
candidate and changes separately, then re-run the ordinary checker. A change
is evidence of a transcription hypothesis, never of semantic equivalence.
Entries with 'review' require a human judgement even if type-checking succeeds.
"""
from copy import deepcopy
import hashlib
import json


def _hash(term):
    data = json.dumps(term, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def _is(term, op, size):
    return isinstance(term, list) and len(term) == size and term[0] == op


def _nodes(term):
    if isinstance(term, list):
        yield term
        for child in term:
            yield from _nodes(child)


def _replace(term, pairs):
    """Simultaneous replacement. Never descend into a replacement."""
    if not isinstance(term, list):
        return term
    for a, b in pairs:
        if term == a:
            return deepcopy(b)
    return [_replace(x, pairs) for x in term]


def _nat_bound(term, env):
    return ((type(term) is int and term >= 0)
            or (_is(term, "var", 2) and env.get(term[1]) == "Nat")
            or (_is(term, "as", 3) and term[1] == "Nat"))


def _same_arguments(typ, base, step):
    if not _is(typ, "arrow", 3):
        return False
    while _is(typ, "arrow", 3):
        if not (_is(base, "lambda", 4) and _is(step, "lambda", 4)
                and base[2] == step[2] == typ[1]):
            return False
        typ, base, step = typ[2], base[3], step[3]
    return not (_is(base, "lambda", 4) or _is(step, "lambda", 4))


def recover(model, errors="", schema=None, *, native=False):
    """Return a detached model plus JSON-serializable, ordered rewrite log.

    Paths identify the subtree at that step, before later ancestor rewrites.
    The public schema and original Lean error are optional. Contract-specific
    transformations require additional evidence and are skipped without it.
    """
    if not isinstance(model, dict) or model.get("version") != "whole-model-1":
        raise ValueError("Expected a whole-model-1 object")
    doc = deepcopy(model)
    changes = []
    error = str(errors)
    schema = schema or {}
    rows = doc["formulas"]
    names = set(doc["axes"]) | set(doc["roots"]) | set(doc.get("bindings", {}))
    for expr in [r["expr"] for r in rows] + [doc.get("observe"), doc.get("raw_type")]:
        for node in _nodes(expr):
            names.update(x for x in node if isinstance(x, str))

    def fresh(stem, meaning):
        i = 1
        while stem + str(i) in names:
            i += 1
        key = stem + str(i)
        names.add(key)
        doc["axes"][key] = meaning
        return key

    def record(rule, path, before, after, review=None):
        entry = dict(rule=rule, path=list(path), before_sha256=_hash(before),
                     after_sha256=_hash(after))
        if review:
            entry["review"] = review
        changes.append(entry)
        return after

    def visit(term, path, env, kind):
        if not isinstance(term, list) or not term:
            return term
        op = term[0]
        scoped = env
        if (op in ("forall", "exists", "lambda", "let", "sum", "prod", "sumIn",
                   "prodIn", "integral", "lintegral", "aeForall", "piType")
                and len(term) >= 4 and isinstance(term[1], str)):
            scoped = {**env, term[1]: term[2]}
        x = [visit(child, path + (i,), scoped if i == len(term)-1 else env, kind)
             for i, child in enumerate(term)]

        def change(rule, result, review=None):
            return record(rule, path, x, result, review)

        if (native and op == "absurdEmpty" and len(x) == 2 and _is(x[1], "var", 2)
                and env.get(x[1][1]) == ["Fin", 0]):
            return change("finite_empty_eliminator", ["finZeroElim", x[1]])

        if (_is(x, "sumCases", 4) and isinstance(x[1], list) and x[1]
                and x[1][0] in ("raw", "input", "fst", "snd")
                and _is(x[2], "lambda", 4) and _is(x[3], "lambda", 4)):
            return change("sum_elim_handlers_first", ["sumCases", x[2], x[3], x[1]])

        if (op in ("sumIn", "prodIn") and len(x) == 5 and x[2] == "Nat"
                and _is(x[3], "range", 2) and _nat_bound(x[3][1], env)):
            if native:
                return change("finite_range_native", [*x[:3], ["finsetRange", x[3][1]], x[4]])
            # Finset.image Fin.val univ : Finset Nat, including n=0.
            ft = ["Fin", x[3][1]]
            idx = fresh("rangeIndex", "Index in the finite interval from zero up to the bound excluded")
            domain = ["image", ["lambda", idx, ft, ["finVal", ["var", idx]]],
                      ["as", ["Finset", ft], ["univ"]]]
            return change("nat_range_finset", [*x[:3], domain, x[4]])

        if (_is(x, "mapList", 3) and _is(x[1], "lambda", 4) and x[1][2] == "Nat"
                and _is(x[2], "range", 2) and _nat_bound(x[2][1], env)):
            if native:
                return change("list_range_native", ["mapList", x[1], ["listRange", x[2][1]]])
            idx = fresh("rangeStep", "Next natural number in the ordered list of indices")
            acc = fresh("rangePrefix", "List of all earlier indices in increasing order")
            typ = ["List", "Nat"]
            step = ["lambda", idx, "Nat", ["lambda", acc, typ,
                    ["append", ["var", acc], ["cons", ["var", idx], ["nil"]]]]]
            return change("nat_range_list", ["mapList", x[1], ["natFold", typ, ["nil"], step, x[2][1]]])

        if (_is(x, "sum", 4) and _is(x[2], "Fin", 2)
                and "AddCommMonoid" in error and "num" in error and ".R" in error):
            return change("pilot_ordered_sum", ["orderedSum", x[2][1], ["lambda", *x[1:]]],
                          "Pilot arithmetic uses its native ascending finite sum.")

        if _is(x, "natFold", 5) and _is(x[3], "lambda", 4) and x[3][2] == x[1] != "Nat":
            typ, base, step, n = x[1:]
            inner = step[3]
            if (_is(inner, "lambda", 4) and inner[2] == "Nat" and inner[1] != step[1]
                    and ["var", inner[1]] not in _nodes(typ)):
                fixed = ["lambda", inner[1], "Nat", ["lambda", step[1], typ, inner[3]]]
                return change("nat_rec_index_first", ["natFold", typ, base, fixed, n])
            if _same_arguments(typ, base, inner):
                idx = fresh("recStep", "Unused natural iteration index of this recurrence")
                return change("nat_rec_implicit_index",
                              ["natFold", typ, base, ["lambda", idx, "Nat", step], n])

        if (kind in ("constraint", "objective") and (schema.get("plan_cases")
                or (not schema and "Contract" in error and "GPlan" in error))
                and doc.get("raw_type") == ["pairType", "Plan", "Bool"]
                and _is(x, "if", 4) and x[1] == ["eq", ["parameter"], ["boolTrue"]]):
            plan = ["fst", ["raw"]]
            if (["fst", plan] in _nodes(x[2]) and ["snd", plan] in _nodes(x[2])
                    and plan in _nodes(x[3])):
                left = fresh("singlePlan", "Plan in the false parameter branch")
                right = fresh("pairedPlan", "Pair of plans in the true parameter branch")
                target = "Prop" if kind == "constraint" else "Real"
                return change("dependent_plan_elimination", ["boolPlanCases", target, plan,
                    left, _replace(x[3], [(plan, ["var", left])]),
                    right, _replace(x[2], [(plan, ["var", right])])])

        if ("MeasurableSpace (AdaptedBookingScopes.Action p)" in error
                and _is(x, "measurable", 2) and _is(x[1], "app", 3)
                and x[1][1] == ["field", ["fst", ["raw"]], "accept"]):
            # For a finite discrete output, measuring singleton preimages
            # characterizes measurability without a codomain typeclass.
            action = fresh("actionLabel", "One possible discrete booking decision")
            sample = fresh("samplePath", "Request path on which this booking decision is made")
            at = ["coordType", "AdaptedBookingScopes.Action", ["parameter"]]
            pt = ["coordType", "AdaptedBookingScopes.Path", ["parameter"]]
            fiber = ["lambda", sample, pt, ["eq", ["app", x[1], ["var", sample]], ["var", action]]]
            return change("finite_action_measurable_fibers",
                          ["forall", action, at, ["measurableSet", ["setOf", fiber]]],
                          "Read the finite Option-valued booking action as a discrete measurable space.")

        if (kind == "constraint" and "finiteIncrementMean" in error and "gamma" in error
                and x == ["app", ["field", ["input"], "finiteIncrementMean"],
                          ["field", ["input"], "gamma"]]):
            kernels = [node[2] for r in rows if r["kind"] == "objective"
                       for node in _nodes(r["expr"]) if _is(node, "app", 3)
                       and node[1] == ["field", ["input"], "stieltjes"]]
            if (kernels and all(k == kernels[0] for k in kernels)
                    and _is(kernels[0], "lambda", 4)
                    and kernels[0][2:] == ["Real", ["exp", ["sub", 0,
                        ["mul", x[2], ["var", kernels[0][1]]]]]]):
                return change("reuse_stieltjes_discount", ["app", x[1], deepcopy(kernels[0])],
                              "Use the objective's discount function in the integrability predicate.")

        if (kind == "objective" and "type mismatch" in error and _is(x, "lintegral", 5)
                and x[3] == ["field", ["input"], "paths"]
                and _is(x[4], "tsum", 2) and _is(x[4][1], "lambda", 4)
                and x[4][1][2] == "Nat" and _is(x[4][1][3], "cast", 3)
                and x[4][1][3][1] == "Value"):
            body = x[4][1][3][2]
            costs = ["discount", "purchaseCost", "flushCost", "lostCost"]
            if (all(["field", ["input"], k] in _nodes(body) for k in costs)
                    and all(any(["le", 0, ["field", ["input"], k]] in _nodes(r["expr"])
                                for r in rows if r["kind"] == "input") for k in costs)):
                return change("explicit_ennreal_cost",
                              [*x[:4], ["tsum", [*x[4][1][:3], ["ennrealOfReal", body]]]],
                              "ENNReal.ofReal truncates negative values. Check nonnegativity of the entire daily cost on the path law before accepting this candidate.")
        return x

    positive = [r["expr"][1] for r in rows if r["kind"] == "input"
                and _is(r["expr"], "ge", 3) and r["expr"][2] == 1
                and _is(r["expr"][1], "field", 3) and r["expr"][1][1] == ["parameter"]]
    for i, row in enumerate(rows):
        path = ("formulas", i, "expr")
        expr = visit(row["expr"], path, {}, row["kind"])
        # The Pilot scalar type has no ring laws. Only restore a declared
        # binary variable, never treat general products or natural numbers
        # as if they had ordinary real subtraction.
        if (native and row["kind"] == "constraint"
                and "only zero or one" in row.get("meaning", "").lower()
                and "AddCommMonoid" in error and "num" in error and ".R" in error):
            leaf, at = expr, path
            while _is(leaf, "forall", 4):
                leaf, at = leaf[3], at + (3,)
            if (_is(leaf, "eq", 3) and _is(leaf[1], "mul", 3)
                    and type(leaf[2]) is int and leaf[2] == 0):
                value = leaf[1][1]
                if (leaf[1][2] == ["sub", 1, value] and isinstance(value, list)
                        and value and value[0] == "app" and ["raw"] in _nodes(value)):
                    direct = ["or", ["eq", value, 0], ["eq", deepcopy(value), 1]]
                    record("declared_binary_domain", at, leaf, direct,
                           "按原稿明确给出的零一取值域转写。多项式测试在实数上等价，在自然数截断减法上不等价。")
                    leaf[:] = direct
        if row["kind"] == "constraint" and "OfNat (Fin " in error:
            for bound in positive:
                typ = ["Fin", bound]
                zero = ["as", typ, 0]
                if zero in _nodes(expr):
                    k = fresh("firstIndex", "Unique zero index in the required nonempty interval")
                    body = _replace(expr, [(zero, ["var", k])])
                    expr = record("positive_fin_zero_witness", path, expr, ["exists", k, typ,
                                  ["and", ["eq", ["finVal", ["var", k]], 0], body]])
        row["expr"] = expr
    if "observe" in doc:
        doc["observe"] = visit(doc["observe"], ("observe",), {}, "observe")
    if "IsEmpty" in error and "Fin 0" in error:
        _empty_history(doc, record)
    if "length" in error and "WholeReference.O p → ℝ" in error and "GValue" in error:
        _duration_vector(doc, record)
    return doc, changes


def _empty_history(doc, record):
    """Represent the unique function on Fin 0 as an unobserved factor."""
    raw = doc.get("raw_type")
    if not (_is(raw, "pairType", 3) and _is(raw[2], "pairType", 3)
            and _is(raw[2][2], "piType", 4) and raw[2][2][2] == "Nat"
            and _is(raw[2][2][3], "arrow", 3)):
        return
    rec = raw[2][2]
    fn = rec[3][1]
    if not (_is(fn, "arrow", 3) and fn[1] == ["Fin", ["var", rec[1]]]
            and not any(n and n[0] == "var" for n in _nodes(fn[2]))):
        return
    bad = []
    for row in doc["formulas"]:
        if row["kind"] == "input":
            continue
        for x in _nodes(row["expr"]):
            if (len(x) >= 4 and x[:3] == ["app", ["snd", ["snd", ["raw"]]], 0]
                    and _is(x[3], "lambda", 4) and x[3][2] == ["Fin", 0]
                    and x[3][3] == ["absurdEmpty", ["var", x[3][1]]]):
                bad.append(x[3])
    if not bad:
        return
    total = sum(1 for row in doc["formulas"] for n in _nodes(row["expr"]) if n in bad)
    if total != len(bad):
        return
    before = deepcopy(doc)
    doc["raw_type"] = ["pairType", raw, ["arrow", ["Fin", 0], fn[2]]]
    doc["roots"] = {("raw.fst" + key[3:] if key == "raw" or key.startswith("raw.") else key): val
                    for key, val in doc["roots"].items()}
    doc["roots"]["raw"] = "Original decision together with the unique empty history function"
    doc["roots"]["raw.snd"] = "Unique history on the empty index set at the initial time"
    pairs = [(u, ["snd", ["raw"]]) for u in bad] + [(["raw"], ["fst", ["raw"]])]
    for row in doc["formulas"]:
        row["expr"] = _replace(row["expr"], pairs)
    doc["observe"] = _replace(doc.get("observe", ["raw"]), pairs)
    record("unique_empty_history_factor", (), before, doc,
           "The added unobserved Fin 0 function has exactly one possible value.")


def _duration_vector(doc, record):
    """Fix scalar/vector storage without changing any arithmetic or inequalities."""
    raw = doc.get("raw_type")
    dur_type = ["arrow", ["Fin", ["field", ["parameter"], "operations"]], "Real"]
    if not (_is(raw, "pairType", 3) and raw[1] == "Plan" and _is(raw[2], "pairType", 3)
            and _is(raw[2][2], "pairType", 3) and raw[2][2][2] == dur_type
            and doc.get("observe") == ["fst", ["raw"]]
            and doc.get("bindings", {}).get("length") == {"meaning": "Makespan"}
            and "duration" in doc["roots"].get("raw.snd.snd.snd", "").lower()):
        return
    length = ["field", ["fst", ["raw"]], "length"]
    aux = ["snd", ["snd", ["snd", ["raw"]]]]
    if not (any(r["kind"] == "objective" and r["expr"] == length for r in doc["formulas"])
            and any(_is(n, "app", 3) and n[1] == aux for r in doc["formulas"]
                    for n in _nodes(r["expr"]))):
        return
    before = deepcopy(doc)
    for row in doc["formulas"]:
        row["expr"] = _replace(row["expr"], [(length, aux), (aux, length)])
    raw[2][2][2] = "Real"
    doc["roots"].update({
        "raw.fst": "Public schedule with selections, start times and per-operation occupation durations",
        "raw.snd": "Auxiliary resource usage, operation ordering and scalar makespan",
        "raw.snd.snd": "Auxiliary ordering indicators and scalar makespan",
        "raw.snd.snd.snd": "Scalar makespan of the schedule",
    })
    record("public_duration_auxiliary_makespan", (), before, doc,
           "Public length is a vector despite its scalar label. Expose the existing duration vector there and keep the scalar makespan private.")
