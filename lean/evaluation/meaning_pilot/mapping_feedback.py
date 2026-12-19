"""Participant-facing clarification requests; all identifiers refer to the submission."""

from symbol_matching import Unmapped


class Clarification(Unmapped):
    def __init__(self, issues):
        self.issues = issues
        super().__init__("；".join(f"{i['local_id']}：{i['message']}" for i in issues))


def item(section, local_id, path, meaning, code, message, request):
    return dict(section=section, local_id=local_id, path=path, meaning=meaning,
                code=code, message=message, request=request)


def axis_item(key, meaning, code):
    duplicate = code == "duplicate-axis"
    return item("axes", key, "/axes/" + key.replace("~", "~0").replace("/", "~1"),
                meaning, code,
                "多个本地集合的说明指向同一种业务对象。" if duplicate else "集合的中文说明无法唯一确定其业务对象。",
                "说明这个下标逐一枚举题面中的哪类对象，以及它与其他下标的区别。")


def formula_item(i, row, code):
    conflict = code == "formula-quote-conflict"
    result = item("formulas", row["id"], f"/formulas/{i}/meaning", row["meaning"], code,
                  "公式说明与引用的题面短语分别指向不同业务要求。" if conflict else "该行说明可以指向多个业务要求。",
                  "根据已有表达式说明此行约束谁、比较什么量，以及比较方向；有摘录时请核对两者所指的要求。")
    if "quote" in row:
        result["quote"] = row["quote"]
    return result


def symbol_issues(doc, matching):
    details = matching["symbols"]
    problems = {}
    for local in matching.get("issues", {}):
        d = details[local]
        if not d["shape_candidates"]:
            problems[local] = ("shape-mismatch", "当前下标、值类型和输入或决策身份的组合无法对应。",
                               "逐个说明各下标指代的对象，并核实所声明的类型和身份。如果这确实是模型的维度，仅修改说明无法消除差异。")
        elif "quote_candidates" in d:
            problems[local] = ("quote-conflict", "提交的摘录与符号声明未能共同定位同一业务量。",
                               "核对摘录是否只指向这个量，补充其业务含义、适用对象及取值方向。")
        elif d["meaning_evidence"]:
            problems[local] = ("meaning-shape-conflict", "已有说明指向的量与声明的索引或类型不相容。",
                               "核对所指业务量与各下标的对象，确认该量是题面给定的数据还是需要作出的决定。")
        else:
            problems[local] = ("unsupported-meaning", "当前说明缺少可核对的业务含义。",
                               "用题面用语说明谁的什么量、给定还是待选；若为零一状态，请说明取一代表什么。也可引用唯一指向该量的题面原文。")
    for local in matching.get("alternatives", {}):
        problems[local] = ("ambiguous-meaning", "目前的说明可以指向多个同类业务量。",
                           "写明该量与同类量的区别，例如属于哪一组、作用在哪个对象上；可附上只描述该量的题面短语。")
    if matching["status"] == "no-complete-matching":
        # A maximum matching singles out an arbitrary loser of a collision.
        # Include the other declarations competing for the same roles.
        pending = set(matching["unassigned_symbols"])
        related = set(pending)
        while pending:
            occupied = {r for k in pending for r in details[k]["eligible"]}
            pending = {k for k, d in details.items() if k not in related and occupied.intersection(d["eligible"])}
            related.update(pending)
        for local in related:
            problems[local] = ("overlapping-meanings", "这些声明的现有说明无法分别对应到不同的业务量。",
                               "说明该符号与其他同类声明的分别，核对每个输入或决策各自表示的业务量。")
    result = []
    for i, s in enumerate(doc["symbols"]):
        key = s["id"]
        if key not in problems:
            continue
        entry = item("symbols", key, f"/symbols/{i}/meaning", s["meaning"], *problems[key])
        if "quote" in s:
            entry["quote"] = s["quote"]
        entry["declared_axes"] = s.get("axes")
        result.append(entry)
    return result


def for_return(doc, trace, error, role_count):
    if isinstance(error, Clarification):
        issues = error.issues
    else:
        matching = trace["symbol_matching"]
        issues = symbol_issues(doc, matching)
        if len(doc["symbols"]) != role_count:
            short = len(doc["symbols"]) < role_count
            issues.append(item("symbols", None, "/symbols", None,
                               "missing-declaration" if short else "extra-declaration",
                               "独立声明的数量不足以覆盖全部业务量。" if short else "独立声明数超过当前一一对应可覆盖的业务量数。",
                               "请按题面核对各项独立声明。若需新增、移除或合并符号，应作为模型变更另行提交。"))
    return {
        "action": "revise_mapping_text",
        "summary": "本次业务对应未完成，请核对以下项目后重新提交文字说明。",
        "issues": issues,
        "structural_review_required": any(i["code"] in {
            "shape-mismatch", "meaning-shape-conflict", "missing-declaration", "extra-declaration",
        } for i in issues),
    }


def for_annotations(doc, mapped_rows, conflicts):
    """An otherwise fully proved model with a permutation of submitted row labels."""
    local_rows = set()
    for conflict in conflicts:
        matches = conflict["proven_submission_rows"]
        if len(matches) != 1 or mapped_rows[matches[0]]["basis"] not in ("meaning", "statement-quote"):
            return None
        local_rows.add(matches[0])
    if {mapped_rows[k]["reference_id"] for k in local_rows} != {c["reference_id"] for c in conflicts}:
        return None
    issues = []
    for i, row in enumerate(doc["formulas"]):
        if row["id"] in local_rows:
            entry = item("formulas", row["id"], f"/formulas/{i}/meaning", row["meaning"],
                         "annotation-conflict", "该行文字声明的业务对象与逐式证明所使用的配对冲突。",
                         "按现有表达式读取的符号和下标，核对这些行各自描述的对象与取值要求。")
            if "quote" in row:
                entry["quote"] = row["quote"]
            issues.append(entry)
    return {"action": "revise_mapping_text", "summary": "整模已证等价，以下行的文字对应需要澄清。",
            "issues": issues, "structural_review_required": False}
