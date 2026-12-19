"""Eliminate fixed finite input coordinates before the scalar dispatch referee."""

from fractions import Fraction
from . import submit_example

# Roles are declared by meaning. The assignment is only used after proving the
# submitted input predicates uniquely determine every fixed datum.
AXES = {
    "按第一、第二、第三台排序的发电机集合": "G",
    "按正常、指定故障排序的工况集合": "K",
}


def combine(op, values, neutral):
    if not values:
        return neutral
    term = values[0]
    for right in values[1:]:
        term = simplify(op, [term, right])
    return term


def const(v):
    if isinstance(v, Fraction):
        if v in (0, 1):
            return int(v)
        return ["rat", v.numerator, v.denominator]
    return ["true"] if v else ["not", ["true"]]


def value(x):
    if type(x) is int:
        return Fraction(x)
    if x == ["true"]:
        return True
    if x == ["not", ["true"]]:
        return False
    if isinstance(x, list) and x[0] == "rat":
        return Fraction(*x[1:])
    return None


def simplify(op, a):
    vs = [value(x) for x in a]
    if op == "ifProp" and isinstance(vs[0], bool):
        return a[1] if vs[0] else a[2]
    if op == "implies" and isinstance(vs[0], bool):
        return a[1] if vs[0] else ["true"]
    if op == "and":
        if False in [v for v in vs if isinstance(v, bool)]:
            return const(False)
        remain = [x for x in a if value(x) is not True]
        return (
            ["and", *remain] if len(remain) > 1 else (remain[0] if remain else ["true"])
        )
    if op in ("mul", "add"):
        if op == "mul" and any(type(v) is Fraction and v == 0 for v in vs):
            return 0
        ident = 0 if op == "add" else 1
        remain = [x for x in a if value(x) != Fraction(ident)]
        if len(remain) < 2:
            return remain[0] if remain else ident
    if all(v is not None for v in vs):
        if op == "eq":
            return const(vs[0] == vs[1])
        if op == "le":
            return const(vs[0] <= vs[1])
        if op == "ge":
            return const(vs[0] >= vs[1])
        if op == "add":
            return const(sum(vs))
        if op == "mul":
            return const(vs[0] * vs[1])
    return [op, *a]


def to_scalar(doc, profile):
    base = submit_example.sample()
    roles = {s["id"]: profile["fields"].get(s["meaning"]) for s in doc["symbols"]}
    axes = {k: AXES.get(v) for k, v in doc["axes"].items()}
    if None in axes.values() or sorted(axes.values()) != ["G", "K"]:
        raise ValueError("未确定两个固定索引")
    if (
        not all(roles.values())
        or len({r["id"] for r in roles.values()}) != len(profile["fields"])
        or len(roles) != len(profile["fields"])
    ):
        raise ValueError("调度字段缺失、重复或含义不唯一")
    for s in doc["symbols"]:
        r = roles[s["id"]]
        if (r["kind"], r["sort"], r["axes"]) != (
            s["kind"],
            s["sort"],
            [axes[a] for a in s["axes"]],
        ):
            raise ValueError("源字段类型或索引不一致")
    if any("quote" in z for z in [*doc["formulas"], *doc["symbols"]]):
        raise ValueError("需核验引文")
    cardinality = {"G": 3, "K": 2}
    inputs = [r["expr"] for r in doc["formulas"] if r["kind"] == "input"]
    for local, role in axes.items():
        if not any(
            isinstance(term, list)
            and term[0] == "eq"
            and any(
                x == ["size", local] and value(y) == cardinality[role]
                for x, y in ((term[1], term[2]), (term[2], term[1]))
            )
            for term in inputs
        ):
            raise ValueError("固定维度未由输入谓词确定")
    normal = ["a", "b", "c"]
    contingency = ["e", "f", "g"]
    role_values = {("demand",): 1, ("shortage_quadratic",): 10, ("shortage_linear",): 3}
    for i in range(3):
        role_values["generator_order", i] = i + 1
        role_values["capacity", i] = Fraction(1, 4) if i == 2 else 1
        role_values["generation_linear", i] = 2 if i == 2 else 0
    for i in range(2):
        role_values["condition_order", i] = i + 1
    assigned = {}

    def expr(t, env):
        if type(t) is int:
            return t
        op, *a = t
        if op == "rat":
            return const(Fraction(*a))
        if op == "size":
            return const(Fraction(cardinality[axes[a[0]]]))
        if op == "indexValue":
            return const(Fraction(env[a[0]]))
        if op == "at":
            r = roles[a[0]]["id"]
            ix = tuple(env[v] for v in a[1:])
            if r == "p":
                i, j = ix
                return ["at", (normal if j == 0 else contingency)[i]]
            if r in ("delta_1", "sigma_1"):
                return ["at", "u" if r == "delta_1" else "s"]
            key = (r, *ix)
            if key not in role_values:
                raise ValueError("未绑定的参数坐标")
            return const(Fraction(assigned[key])) if key in assigned else ["datum", key]
        if op in ("sum", "all"):
            v, ax, body = a
            vals = [expr(body, {**env, v: i}) for i in range(cardinality[axes[ax]])]
            return combine(
                "add" if op == "sum" else "and", vals, 0 if op == "sum" else ["true"]
            )
        if op not in (
            "eq",
            "le",
            "ge",
            "add",
            "mul",
            "sub",
            "implies",
            "and",
            "ifProp",
            "lt",
            "gt",
            "not",
            "or",
        ):
            raise ValueError("未支持的固定规模表达式：" + op)
        return simplify(op, [expr(t, env) for t in a])

    def conjuncts(t):
        if isinstance(t, list) and t[0] == "and":
            for part in t[1:]:
                yield from conjuncts(part)
        else:
            yield t

    for _ in range(len(role_values) + 1):
        before = len(assigned)
        for row in inputs:
            for t in conjuncts(expr(row, {})):
                if isinstance(t, list) and t[0] == "eq":
                    for key, num in [(t[1], value(t[2])), (t[2], value(t[1]))]:
                        if (
                            isinstance(key, list)
                            and key[0] == "datum"
                            and type(num) is Fraction
                        ):
                            if role_values[key[1]] != num:
                                raise ValueError("输入定义与固定系数不同")
                            assigned[key[1]] = num
        if len(assigned) == before:
            break
    if set(assigned) != set(role_values) or any(
        expr(t, {}) != ["true"] for t in inputs
    ):
        raise ValueError("未证明合法输入域恰为原模型的固定数据")
    # Re-use only the typed coordinate declarations. Every feasible-domain
    # expression and the objective are constructed from the caller's AST.
    rows = [
        dict(r, expr=expr(r["expr"], {}))
        for r in doc["formulas"]
        if r["kind"] != "input"
    ]
    return dict(
        version=doc["version"],
        sense=doc["sense"],
        axes={},
        symbols=base["symbols"],
        formulas=rows,
    )
