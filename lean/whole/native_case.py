"""Evaluate original formula-meaning-1 rows on explicit finite data and decisions."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    sys.path.insert(
        0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot")
    )
    from lean.whole.native_finite import evaluate, UNKNOWN
else:
    from .native_finite import evaluate, UNKNOWN


def exact(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, float)):
        raise ValueError("需要有限有理数")
    return Fraction(str(x))


def run_case(doc, case, preflight):
    declarations = preflight(doc, native=True)
    if set(case) != {"axes", "fields", "subsets"}:
        raise ValueError("用 axes、fields、subsets 提供一个完整有限赋值")
    if set(case["axes"]) != set(doc["axes"]) or set(case["fields"]) != {
        s["id"] for s in declarations
    }:
        raise ValueError("赋值必须提供每个已声明的集合和字段")
    labels = {}
    for axis, raw in case["axes"].items():
        if not isinstance(raw, list):
            raise ValueError(axis + " 必须是有序标签数组")
        vs = [exact(v) for v in raw]
        if len(vs) != len(set(vs)):
            raise ValueError(axis + " 的索引标签重复")
        labels[axis] = vs

    def cast(v, dimensions, sort):
        if dimensions:
            if not isinstance(v, list) or len(v) != len(labels[dimensions[0]]):
                raise ValueError("赋值数组的长度或轴序有误")
            return [cast(x, dimensions[1:], sort) for x in v]
        if sort in ("prop", "bool"):
            if type(v) is not bool:
                raise ValueError("命题或布尔字段必须给出 true 或 false")
            return v
        if sort not in ("nat", "number"):
            raise ValueError("此字段类型缺少有限数值解释")
        num = exact(v)
        if sort == "nat" and (num < 0 or num.denominator != 1):
            raise ValueError("自然数字段超出定义域")
        return num

    fields = {
        s["id"]: cast(case["fields"][s["id"]], s["axes"], s["sort"])
        for s in declarations
    }
    subsets = {}
    for sub in case["subsets"]:
        child, parent = sub["axis"], sub["parent_axis"]
        if (child, parent) in subsets:
            raise ValueError("子集重复")
        groups = sub["members"]
        if not isinstance(groups, list) or len(groups) != len(labels[parent]):
            raise ValueError("父轴长度错误")
        pos = {label: i for i, label in enumerate(labels[child])}
        partitions = []
        for group in groups:
            if not isinstance(group, list):
                raise ValueError("子集应列出元素标签")
            indexes = [pos[exact(v)] for v in group]
            if len(set(indexes)) != len(indexes):
                raise ValueError("重复的子集元素")
            partitions.append(indexes)
        subsets[child, parent] = partitions
    rows = []
    for row in doc["formulas"]:
        try:
            v = evaluate(row["expr"], labels, fields, {}, subsets)
        except KeyError as e:
            raise ValueError("缺少父子集合或索引绑定：" + str(e)) from e
        result = None if v is UNKNOWN else v if isinstance(v, bool) else str(v)
        rows.append(dict(id=row["id"], kind=row["kind"], value=result))
    return {
        "rows": rows,
        "input_checks": [
            r["id"] for r in rows if r["kind"] == "input" and r["value"] is not True
        ],
        "constraint_checks": [
            r["id"]
            for r in rows
            if r["kind"] == "constraint" and r["value"] is not True
        ],
        "objective": next(r["value"] for r in rows if r["kind"] == "objective"),
    }


def diagnostic_cases(doc, preflight):
    # Two diagnostic valuations exercise all rows; neither is a reference instance.
    def gather(term, env, pairs):
        if not isinstance(term, list) or not term:
            return
        op, *a = term
        if op in ("sum", "all", "some", "prod", "sumIn", "allIn", "someIn"):
            var, axis = a[:2]
            if op.endswith("In"):
                if not isinstance(a[2], str):
                    raise ValueError("需要多父轴索引解释")
                pairs.add((axis, env[a[2]]))
            gather(a[-1], {**env, var: axis}, pairs)
        else:
            for v in a:
                gather(v, env, pairs)

    pairs = set()
    for row in doc["formulas"]:
        gather(row["expr"], {}, pairs)
    out = []
    for ordinal in (0, 1):
        axes = {k: [ordinal] for k in doc["axes"]}
        fields = {}
        for s in doc["symbols"]:
            v = bool(ordinal) if s["sort"] in ("prop", "bool") else ordinal
            for axis in s["axes"]:
                v = [v]
            fields[s["id"]] = v
        sub = [
            dict(axis=a, parent_axis=b, members=[[ordinal]] if ordinal else [[]])
            for a, b in sorted(pairs)
        ]
        replay = run_case(doc, dict(axes=axes, fields=fields, subsets=sub), preflight)
        out.append(
            dict(
                label=ordinal,
                rows=len(replay["rows"]),
                undefined=sum(r["value"] is None for r in replay["rows"]),
                input_predicates_true=not replay["input_checks"],
                constraint_predicates_true=not replay["constraint_checks"],
                objective=replay["objective"],
            )
        )
    return out


if __name__ == "__main__":
    import judge
    from syntax import preflight

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("case", type=Path)
    args = parser.parse_args()
    out = run_case(
        judge.unpack(args.submission.read_bytes()),
        json.loads(args.case.read_bytes(), parse_float=str),
        preflight,
    )
    print(json.dumps(out, ensure_ascii=False, indent=2))
