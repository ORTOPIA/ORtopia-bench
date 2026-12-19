"""Whole-expression comparison against an independently transcribed source model."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

SIGNATURES = json.loads(
    Path(__file__).with_name("native_symbolic_roles.json").read_bytes()
)


def at(name, *args):
    return ["at", name, *args]


def op(name, *args):
    return [name, *args]


def bind(opname, variables, body):
    domains = {"i": "I", "j": "J", "w": "Omega", "t": "T", "u": "T"}
    for v in reversed(variables):
        body = [opname, v, domains[v], body]
    return body


def scheduling():
    # Source M1--M11 and the active_processing_interval definition. t and u
    # are labels in the given finite set of integer times, not its array offsets.
    x = at("x", "i", "j")
    z = at("z", "i", "j", "t", "w")
    p = at("p", "i", "j", "w")
    t = op("indexValue", "t")
    u = op("indexValue", "u")
    finish = at("beta", "w")
    mf = at("beta_machine", "i", "w")
    assignment = bind("sum", "i", x)
    completion = bind("sum", "t", op("mul", op("add", t, p), z))
    active = op("and", op("le", u, t), op("lt", t, op("add", u, p)))
    use = bind(
        "sum",
        "ju",
        op(
            "ifProp",
            active,
            op("mul", at("c", "i", "j"), at("z", "i", "j", "u", "w")),
            0,
        ),
    )
    rows = [
        ("input", "processing time", bind("all", "ijw", op("lt", 0, p))),
        ("objective", "M1", bind("sum", "w", op("mul", at("pi", "w"), finish))),
        ("constraint", "M2", bind("all", "j", op("eq", assignment, 1))),
        ("constraint", "M3", bind("all", "iw", op("le", mf, finish))),
        ("constraint", "M4", bind("all", "ijw", op("le", completion, finish))),
        ("constraint", "M5", bind("all", "ijtw", op("le", z, x))),
        ("constraint", "M6", bind("all", "jw", op("eq", bind("sum", "it", z), 1))),
        ("constraint", "M7", bind("all", "itw", op("le", use, at("K", "i")))),
        (
            "constraint",
            "M8",
            bind(
                "all", "ijtw", op("implies", op("lt", t, at("r", "j")), op("eq", z, 0))
            ),
        ),
        ("constraint", "M9", bind("all", "ij", op("binary", x))),
        ("constraint", "M10", bind("all", "ijtw", op("binary", z))),
        ("constraint", "M11a", bind("all", "w", op("le", 0, finish))),
        ("constraint", "M11b", bind("all", "iw", op("le", 0, mf))),
    ]
    return rows


def partition():
    # On the supplied complete family of s-clubs, binary incidence is the
    # characteristic function used by the source's restricted sum in (2b).
    i, j, g = "i", "j", "g"
    adj = at("adjacent", i, j)
    take = at("lambda", g)
    member = at("membership", i, g)
    limit = at("diameter_limit")
    return [
        (
            "input",
            "undirected graph",
            ["all", i, "V", ["all", j, "V", op("eq", adj, at("adjacent", j, i))]],
        ),
        (
            "input",
            "positive integer diameter",
            op("and", op("nat", limit), op("lt", 0, limit)),
        ),
        (
            "input",
            "indicator representation",
            ["all", i, "V", ["all", g, "S", op("binary", member)]],
        ),
        ("objective", "(2a)", ["sum", g, "S", take]),
        (
            "constraint",
            "(2b)",
            ["all", i, "V", op("eq", ["sum", g, "S", op("mul", member, take)], 1)],
        ),
        ("constraint", "(2c)", ["all", g, "S", op("binary", take)]),
    ]


def freight():
    # A(p) and P(k) are input incidences. The official observation sets x to
    # zero off P(k), so the zero-padded array has exactly the same observation.
    k, p, a = "k", "p", "a"
    take, opened, demand = at("x", k, p), at("y", a), at("d", k)

    def paths(operator, body):
        return [operator, p, "P", k, body]

    def uses_arc():
        return ["someIn", "b", "A", p, ["idxEq", a, "b"]]

    use = paths("sumIn", ["ifProp", uses_arc(), take, 0])

    def endpoint(name):
        return ["some", "n", "N", op("eq", at(name, k), ["indexValue", "n"])]

    fee = ["sumIn", a, "A", p, at("c", a)]
    transport = ["sum", k, "K", op("mul", demand, paths("sumIn", op("mul", fee, take)))]
    fixed = ["sum", a, "A", op("mul", opened, at("f", a))]
    member = ["someIn", "q", "P", k, ["idxEq", p, "q"]]
    return [
        (
            "input",
            "origin and destination",
            ["all", k, "K", op("and", endpoint("s"), endpoint("t"))],
        ),
        ("input", "positive demand", ["all", k, "K", op("lt", 0, demand)]),
        (
            "input",
            "arc data",
            [
                "all",
                a,
                "A",
                op("and", *[op("le", 0, at(f, a)) for f in ("c", "u", "f")]),
            ],
        ),
        ("objective", "Path-FCNF objective", op("add", transport, fixed)),
        ("constraint", "(7)", ["all", k, "K", op("eq", paths("sumIn", take), 1)]),
        (
            "constraint",
            "(8)",
            [
                "all",
                a,
                "A",
                op(
                    "le",
                    ["sum", k, "K", op("mul", use, demand)],
                    op("mul", opened, at("u", a)),
                ),
            ],
        ),
        ("constraint", "(9)", ["all", a, "A", op("binary", opened)]),
        ("constraint", "(10)", ["all", k, "K", ["all", a, "A", op("le", use, opened)]]),
        ("constraint", "(D)", ["all", k, "K", paths("allIn", op("binary", take))]),
        (
            "constraint",
            "canonical padding of the observable plan",
            [
                "all",
                k,
                "K",
                ["all", p, "P", op("implies", op("not", member), op("eq", take, 0))],
            ],
        ),
    ]


def packing():
    i, j, w = "i", "j", "w"

    def all_axes(names, value):
        for v in reversed(names):
            value = ["all", v, {"i": "I", "j": "J", "w": "Omega"}[v], value]
        return value

    prob, size = at("p", w), at("xi", i, w)
    cap, big, eps = at("t", j), at("M", j, w), at("epsilon")
    x, y, z = at("x", j), at("y", i, j), at("z", j, w)
    cost = op(
        "add",
        ["sum", j, "J", op("mul", x, at("ca", j))],
        ["sum", i, "I", ["sum", j, "J", op("mul", y, at("cb", i, j))]],
    )
    load = ["sum", i, "I", op("mul", size, y)]
    return [
        ("input", "nonnegative sizes", all_axes("iw", op("le", 0, size))),
        ("input", "nonnegative capacities", all_axes("j", op("le", 0, cap))),
        ("input", "probability masses", all_axes("w", op("le", 0, prob))),
        ("input", "total probability", op("eq", ["sum", w, "Omega", prob], 1)),
        ("input", "risk interval", op("and", op("le", 0, eps), op("le", eps, 1))),
        ("objective", "(1a)", cost),
        ("constraint", "(1b)", all_axes("ij", op("le", y, x))),
        ("constraint", "(1c)", all_axes("i", op("eq", ["sum", j, "J", y], 1))),
        (
            "constraint",
            "(1d)",
            all_axes(
                "jw", op("le", op("add", load, op("mul", op("sub", big, cap), z)), big)
            ),
        ),
        (
            "constraint",
            "(1e)",
            all_axes(
                "j",
                op("le", op("sub", 1, eps), ["sum", w, "Omega", op("mul", prob, z)]),
            ),
        ),
        ("constraint", "(1f) opening", all_axes("j", op("binary", x))),
        ("constraint", "(1f) assignment", all_axes("ij", op("binary", y))),
        ("constraint", "(1f) scenario certificate", all_axes("jw", op("binary", z))),
    ]


MODELS = {"P0007": freight, "P0029": packing, "P0079": scheduling, "P0198": partition}
TRANSFERS = {
    "P0007": "按给定 P(k)、A(p) 复核原路径目标与式 (7)–(10)、(D)。源模型观察量把不可选路径补零。对完整决策数组作相同补零，两个方向均保持运输方案、启用弧和费用。额外的端点元数据只要求端点属于节点集，给定网络满足该条件。收缩到官方路径关联表时可擦除端点。",
    "P0079": "M1–M11 的全部输入条件、可行域和目标在带类型的有限求和下逐项恒等。0/1 与 Bool 双向转换，给定时间集合外的开工量补零，两个方向保留指派、开工计划和目标。",
    "P0198": "以原题给定的完整可选群组族为输入。逐元素把 0/1 关联转成 Bool，再转回 0/1 是恒等映射；(2b) 的条件求和与乘关联值后求和一致。原样传递每个群组的选择即可双向保持分区和目标 (2a)。图与正整数直径是给定元数据，不进入选组决策。在只保留关联表的形式接口上，可用任意对称邻接关系与正整数作为额外元数据的见证。",
}


def normalize(term, axes, fields, env):
    if type(term) is int:
        return ("literal", term)
    op, *a = term
    if op == "at":
        return ("at", fields[a[0]], *(env[i] for i in a[1:]))
    if op == "indexValue":
        return ("indexValue", env[a[0]])
    if op == "idxEq":
        return (op, *sorted([env[a[0]], env[a[1]]]))
    if op in ("allIn", "sumIn", "someIn", "some"):
        name, axis = a[:2]
        key = axes[axis]
        if name in env:
            raise ValueError("shadowed binder")
        ident = (key, sum(other[0] == key for other in env.values()))
        parent = () if op == "some" else (env[a[2]],)
        return (
            op,
            ident,
            *parent,
            normalize(a[-1], axes, fields, {**env, name: ident}),
        )
    if op in ("all", "sum"):
        ctx = env.copy()
        bound = []
        body = term
        while isinstance(body, list) and body[0] == op:
            _, name, axis, body = body
            axis = axes[axis]
            if name in ctx:
                raise ValueError("shadowed binder")
            ident = (axis, sum(other[0] == axis for other in ctx.values()))
            bound.append(ident)
            ctx[name] = ident
        return (op, tuple(sorted(bound)), normalize(body, axes, fields, ctx))
    children = [normalize(t, axes, fields, env) for t in a]
    if op in ("ge", "gt"):
        op = {"ge": "le", "gt": "lt"}[op]
        children.reverse()
    if op in ("eq", "mul", "add", "and"):
        children.sort(key=repr)
    return (op, *children)


def match(pid, doc, folder):
    spec = SIGNATURES[pid]

    def pin(p):
        return sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()

    src = (
        Path(__file__).resolve().parents[1] / "evaluation" / pid / "Reference.lean"
        if "contract" in spec
        else folder / "lean/WholeReference.lean"
    )
    if "contract" in spec and (
        not src.with_name("Contract.lean").is_file()
        or pin(src.with_name("Contract.lean")) != spec["contract"]
    ):
        return None
    if not src.is_file():
        return None
    if (
        pin(folder / "mathematical_model.tex") != spec["tex"]
        or pin(src) != spec["lean"]
    ):
        return None
    if doc["sense"] != "min":
        return None
    axes = {a: spec["axes"].get(m) for a, m in doc["axes"].items()}
    fields = {}
    if sorted(axes.values(), key=str) != sorted(spec["axes"].values()):
        return None
    for s in doc["symbols"]:
        f = spec["fields"].get(s["meaning"])
        if not f or (s["kind"], s["sort"], [axes[a] for a in s["axes"]]) != (
            f["kind"],
            f["sort"],
            f["axes"],
        ):
            return None
        fields[s["id"]] = f["id"]
    if sorted(fields.values()) != sorted(v["id"] for v in spec["fields"].values()):
        return None
    ids = {v: v for v in axes.values()}
    fs = {v: v for v in fields.values()}
    try:
        rows = MODELS[pid]()
        expected = Counter((k, normalize(t, ids, fs, {})) for k, _, t in rows)
        actual = Counter(
            (r["kind"], normalize(r["expr"], axes, fields, {})) for r in doc["formulas"]
        )
    except (KeyError, ValueError, TypeError, IndexError):
        return None
    if expected != actual:
        return None
    certificate = dict(
        method="typed-source-expression-normalization",
        reference_tex_sha256=spec["tex"],
        reference_lean_sha256=spec["lean"],
        matched_source=[name for _, name, _ in rows],
        axis_binding=axes,
        field_binding=fields,
    )
    if "contract" in spec:
        certificate["reference_contract_sha256"] = spec["contract"]
    if pid == "P0029":
        return dict(
            whole="not-graded",
            stage="conditional-symbolic-match",
            reason="在有效大 M 的共同输入域上，(1a)–(1f) 的业务可行域和目标已经证明一致。原题形式接口另有 validM 输入前提，提交只在字段含义中说明其有效性，整模输入域尚无证明。",
            certificate=certificate,
            remaining_obligation="input validM",
        )
    return dict(
        whole="equivalent",
        stage="symbolic-whole-proof",
        reason=TRANSFERS[pid],
        certificate=certificate,
    )
