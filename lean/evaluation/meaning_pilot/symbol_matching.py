"""Ground a complete symbol assignment in declared dimensions and business evidence."""

import re


class Unmapped(ValueError):
    pass


def phrase_forms(text, axis_names):
    """Equivalent noun phrases, allowing leading context supplied by an index axis."""
    text = re.sub(r"^(?:该符号表示|该变量表示|该参数表示|这个量表示|本地)", "", text)
    # Roles referring to a relation retain its subject and object order. Uniformly
    # stripping axis words anywhere would conflate 'A uses B' with 'B uses A'.
    text = re.sub(r"是否(?=使用|采用|选用|经过|属于|覆盖|认可)", "", text)
    text = text.replace("的系数", "系数")
    text = re.sub(r"费用$", "费", text)
    text = re.sub(r"需求量$", "需求", text)
    # A leading dimension in a noun such as "订单运输数量" supplies context.
    # In a relationship, however, it can be the subject: deleting it makes
    # "航段使用航段" indistinguishable from "路径使用航段".
    if re.search(r"属于|隶属|经过|使用|覆盖|服务|包含|采用|选择|认可|成员|关系", text):
        return {text}
    for axis in axis_names:
        if text == f"单位{axis}运输费":
            text = f"{axis}单位运输费"
            break
    forms = {text}
    remainder = text
    while remainder and axis_names:
        # Remove only an actual axis of this field and its grammatical particles.
        for axis in axis_names:
            prefix = re.match(
                r"^(?:给定的?|各个?|每个|每条|逐)?"
                + re.escape(axis)
                + r"(?:上的|中的|下的|内的|上|中|内|下|的|在)?", remainder)
            if prefix and prefix.end() < len(remainder):
                remainder = remainder[prefix.end():]
                forms.add(remainder)
                break
        else:
            break
    return forms


def meaning_edges(meaning, symbols, roles, axes, normalize, candidates):
    exact = candidates(meaning, symbols)
    if exact:
        return {key: {"basis": "meaning", "phrase": meaning} for key in exact}

    evidence = {}
    for role, aliases in symbols.items():
        axis_names = sorted({normalize(word) for axis in roles[role].axes for word in axes[axis]},
                            key=lambda word: (-len(word), word))
        local = phrase_forms(normalize(meaning), axis_names)
        for alias in aliases:
            gold = phrase_forms(normalize(alias), axis_names)
            # A registered qualified business noun can support its family name.
            # Explicit ordinals and polarity in a submitted phrase are retained.
            family = set()
            if "货物容量" in gold:
                family.add("容量")
            if any(re.fullmatch(r"第[一二三四五六七八九十0-9]+组偏移(?:项|系数)?", g) for g in gold):
                family.update(("偏移系数", "偏移项", "偏移"))
            common = local & (gold | family)
            if common:
                evidence[role] = {"basis": "business-phrase", "phrase": alias,
                                  "shared": max(common, key=lambda s: (len(s), s))}
                break
    return evidence


def complete_matching(edges, targets, diagnostics):
    """Find a perfect matching and identify alternatives via alternating cycles."""
    owner = {}

    def augment(local, seen):
        for role in sorted(edges[local]):
            if role in seen:
                continue
            seen.add(role)
            if role not in owner or augment(owner[role], seen):
                owner[role] = local
                return True
        return False

    for local in sorted(edges, key=lambda k: (len(edges[k]), k)):
        augment(local, set())
    match = {local: role for role, local in owner.items()}
    if len(match) != len(edges) or set(owner) != set(targets):
        diagnostics.update(status="no-complete-matching",
                           unassigned_symbols=sorted(edges.keys() - match.keys()),
                           unassigned_roles=sorted(set(targets) - owner.keys()))
        raise Unmapped("符号业务证据与类型条件未形成完整一一对应：" +
                       ", ".join(diagnostics["unassigned_symbols"] + diagnostics["unassigned_roles"]))
    graph = {local: {owner[r] for r in choices} for local, choices in edges.items()}
    reach = {}
    for start in graph:
        seen, pending = set(), [start]
        while pending:
            local = pending.pop()
            if local not in seen:
                seen.add(local)
                pending.extend(graph[local] - seen)
        reach[start] = seen
    ambiguous = {}
    for local, choices in edges.items():
        # An unused local->role edge is part of another perfect matching iff
        # its current owner has an alternating path back to this local.
        possible = sorted(r for r in choices if local in reach[owner[r]])
        if len(possible) > 1:
            ambiguous[local] = possible
    if ambiguous:
        diagnostics.update(status="ambiguous", alternatives=ambiguous)
        raise Unmapped("存在多种满足全部声明的一一对应：" + ", ".join(sorted(ambiguous)))
    diagnostics["status"] = "unique"
    return match


def resolve(declarations, axis_map, roles, symbols, axes, anchors, sorts, trace,
            normalize, candidates):
    diagnostics = {"status": "pending", "symbols": {}}
    trace["symbol_matching"] = diagnostics
    edges = {}
    issues = {}
    for decl in declarations:
        local = decl["id"]
        order = [axis_map[a] for a in decl["axes"]]
        shape = {key for key, r in roles.items()
                 if sorted(order) == sorted(r.axes) and r.lean_type == sorts[decl["sort"]]
                 and (decl["kind"] is None or (r.group == "input") == (decl["kind"] == "input"))}
        support = meaning_edges(decl["meaning"], symbols, roles, axes, normalize, candidates)
        choices = set(support)
        quote = decl.get("quote")
        issue = ""
        if quote:
            quoted = {key for key, phrases in symbols.items() if quote in [*phrases, *anchors.get(key, [])]}
            # A quote may explain a neutral local label. It must not override
            # incompatible or uninterpreted claims such as a reversed 0/1 meaning.
            neutral = re.fullmatch(r"(?:共同的)?本地(?:业务量|符号|变量|参数|简称)", normalize(decl["meaning"]))
            if len(quoted) != 1:
                issue = "题面摘录无法唯一定位业务量"
            elif not (choices & quoted or (not choices and neutral)):
                issue = "符号含义与题面摘录不一致或缺少可核对的含义"
            choices = quoted if not issue else set()
        eligible = choices & shape
        if not shape:
            issue = (f"索引轴 {order}、值类型 {decl['sort']}、类别 {decl['kind']} "
                     "没有相容的参考角色")
        elif not eligible and not issue:
            issue = "符号含义没有相符的业务证据" if not choices else "符号含义与结构不符"
        detail = {"axis_order": order, "shape_candidates": sorted(shape),
                  "meaning_evidence": support, "eligible": sorted(eligible)}
        if quote:
            detail.update(quote=quote, quote_candidates=sorted(quoted))
        if issue:
            detail["issue"] = issues[local] = issue
        diagnostics["symbols"][local] = detail
        edges[local] = eligible
    if issues:
        diagnostics.update(status="incompatible", issues=issues)
        structural_first = sorted(issues, key=lambda key: bool(diagnostics["symbols"][key]["shape_candidates"]))
        raise Unmapped("；".join(f"{local}：{issues[local]}" for local in structural_first))
    return complete_matching(edges, symbols, diagnostics)
