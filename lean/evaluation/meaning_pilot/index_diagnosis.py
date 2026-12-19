"""Identify the scope of the P0007 shared-path field before invoking Lean."""

import re
import grade
import index_certificate


# The identifiers below belong to the reference business contract. The values
# are reviewed descriptions of its roles and verbatim spans from the statement.
ROLE_SCOPE = {
    "allowed": {
        "submitted_axes": ("cargo", "path"),
        "reference_axes": ("cargo", "path"),
        "phrases": {"货物的可行路径", "货物允许使用这条路径"},
        "quotes": {"每种货物可以从全部可行起终点路径中选择"},
    },
    "uses": {
        "submitted_axes": ("cargo", "path", "arc"),
        "reference_axes": ("path", "arc"),
        "phrases": {"货物的这条路径是否经过指定弧", "路径经过运输弧", "路径是否经过运输弧"},
        "quotes": {"某条路径所经过的弧构成该路径的用弧范围"},
    },
}


def explains_incidence_axes(text, axes):
    """Recognize a positive use-of-arc statement with explicitly bound indices."""
    nouns = {"cargo": "货物", "path": "路径", "arc": "运输弧"}
    bindings = [rf"\s*(?P<{axis}>[A-Za-z][A-Za-z0-9_]*)\s*是{nouns[axis]}" for axis in axes]
    description = (
        rf"给定的布尔输入。第一个下标{bindings[0]}[，,]第二个{bindings[1]}[，,]第三个{bindings[2]}。"
        r"取真表示货物\s*(?P=cargo)\s*的路径\s*(?P=path)\s*经过弧\s*(?P=arc)\s*"
        r"(?:。(?:所有货物共用同一套路径编号|原模型按这三个下标读取记录[，,]"
        r"没有约束要求不同货物在同一路径和同一弧上的记录相等))?。?"
    )
    match = re.fullmatch(description, text.strip())
    return match is not None and len(set(match.groups())) == 3


def scoped_inputs(declarations, axis_map, roles, normalize, *, require_axis_explanation=False):
    """Require affirmative business evidence and a single possible input for each role."""
    scoped = {}
    for role_id, spec in ROLE_SCOPE.items():
        role = roles.get(role_id)
        if (not role or role.axes != spec["reference_axes"]
                or role.group != "input" or role.lean_type != "Bool"):
            return None
        options = []
        for decl in declarations:
            if decl["sort"] != "bool" or decl["kind"] == "decision":
                continue
            axes = [axis_map[a] for a in decl["axes"]]
            if role_id == "uses" and sorted(axes) == sorted(spec["reference_axes"]):
                # A separate public incidence field might already be present.
                return None
            if sorted(axes) == sorted(spec["submitted_axes"]):
                options.append((decl, axes))
        if len(options) != 1:
            return None
        decl, axes = options[0]
        meaning = normalize(decl["meaning"])
        quote = decl.get("quote")
        if quote and quote not in spec["quotes"]:
            return None
        neutral_quote = quote and meaning in {"本地业务量", "本地符号", "本地参数"}
        supported = meaning in spec["phrases"] or neutral_quote
        if role_id == "uses":
            explicit = explains_incidence_axes(decl["meaning"], axes)
            supported = explicit if require_axis_explanation else supported or explicit
        if decl["kind"] != "input" or not supported:
            return None
        scoped[role_id] = (decl, axes)
    return scoped


def guarded_rows(rows, mask, incidence):
    """Each incidence read in any decision row must have its cargo/path guard."""
    mask_decl, mask_axes = mask
    inc_decl, inc_axes = incidence

    def coordinates(read, env, axes):
        return (env[read[2 + axes.index("cargo")]], env[read[2 + axes.index("path")]])

    def mask_test(test, env):
        if not isinstance(test, list) or test[0] != "eq":
            return None
        for read, literal in ((test[1], test[2]), (test[2], test[1])):
            if (isinstance(read, list) and read[:2] == ["at", mask_decl["id"]]
                    and isinstance(literal, list) and literal[0] == "bool"):
                return literal[1], coordinates(read, env, mask_axes)
        return None

    def visit(node, env, guards, reads):
        if not isinstance(node, list):
            return True
        op, *args = node
        if op == "at":
            if args[0] == inc_decl["id"]:
                reads.append(coordinates(node, env, inc_axes))
                return reads[-1] in guards
            return True
        if op in ("sum", "all", "some"):
            # A fresh binding shadows a same-spelled outer index. Guard facts
            # established for the outer index cannot justify an inner read.
            return visit(args[2], {**env, args[0]: object()}, guards, reads)
        if op in ("if", "implies"):
            if not visit(args[0], env, guards, reads):
                return False
            fact = mask_test(args[0], env)
            for truth, branch in zip((True, False), args[1:]):
                active = guards | {fact[1]} if fact and fact[0] == truth else guards
                if not visit(branch, env, active, reads):
                    return False
            return True
        return all(visit(arg, env, guards, reads) for arg in args)

    checked = []
    for row in rows:
        if row["kind"] == "input":
            continue
        reads = []
        if not visit(row["expr"], {}, set(), reads):
            return None
        if reads:
            checked.append(row["id"])
    return checked


def certificate_inputs(rows, declarations, matching, roles):
    def referenced(node):
        if isinstance(node, list):
            if node[0] == "at":
                yield node[1]
            else:
                for child in node[1:]:
                    yield from referenced(child)

    reads = {local for row in rows if row["kind"] == "input" for local in referenced(row["expr"])}
    inputs = []
    for decl in declarations:
        if decl["kind"] == "input":
            inputs.append(decl)
        elif decl["id"] in reads:
            possible = matching[decl["id"]]["eligible"]
            if not possible or any(roles[k].group != "input" for k in possible):
                return None
            inputs.append({**decl, "kind": "input"})
    return inputs


def diagnose(pid, doc, declarations, trace, roles, normalize, lean, *, require_axis_explanation=False):
    if (pid != "P0007" or trace.get("symbol_matching", {}).get("status") != "incompatible"
            or set(trace["axes"].values()) != {"cargo", "path", "arc"}):
        return None
    scoped = scoped_inputs(declarations, trace["axes"], roles, normalize,
                           require_axis_explanation=require_axis_explanation)
    if not scoped:
        return None
    # A declared cargo-local numbering needs its own reindexing map. Even a
    # valid field obstruction for shared path IDs would not answer that claim.
    local_numbering = r"局部路径|路径局部|路径.{0,6}局部编号|货物.{0,12}(?:分别|独立|单独|各自)编号|按货物.{0,6}编号"
    if any(re.search(local_numbering, normalize(text))
           for item in [*declarations, *doc["formulas"]]
           for text in (item.get("meaning"), item.get("quote")) if text):
        return None
    rows = guarded_rows(doc["formulas"], scoped["allowed"], scoped["uses"])
    if not rows:
        return None
    inputs = certificate_inputs(doc["formulas"], declarations, trace["symbol_matching"]["symbols"], roles)
    if inputs is None:
        return None
    mask = scoped["allowed"][0]["id"]
    field = scoped["uses"][0]["id"]
    pins = grade.reference_pins(pid)
    finding = index_certificate.verify(doc, inputs, trace["axes"], mask, field, lean)
    return {
        **finding, "field": field, "mask": mask, "reference": "uses", "mask_reference": "allowed",
        "scope": "shared-path-identifiers-on-admissible-cargo-path-pairs",
        "meaning": scoped["uses"][0]["meaning"], "mask_meaning": scoped["allowed"][0]["meaning"],
        "axis_order": scoped["uses"][1], "reference_axes": list(ROLE_SCOPE["uses"]["reference_axes"]),
        "checked_rows": rows, "reference_pins": pins,
    }
