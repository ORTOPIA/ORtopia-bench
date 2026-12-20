"""Exact finite evaluation for host-side witnesses. Unfixed coordinates stay unknown."""

from fractions import Fraction
from functools import reduce
from operator import mul
import json
from pathlib import Path
from hashlib import sha256

UNKNOWN = object()
FIXTURES = json.loads(Path(__file__).with_name("native_witnesses.json").read_bytes())


def truth_and(values):
    return (
        False
        if any(v is False for v in values)
        else UNKNOWN if UNKNOWN in values else True
    )


def truth_or(values):
    return (
        True
        if any(v is True for v in values)
        else UNKNOWN if UNKNOWN in values else False
    )


def evaluate(term, axes, fields, env, subsets):
    if type(term) is int:
        return Fraction(term)
    op, *a = term
    if op == "at":
        v = fields[a[0]]
        for i in a[1:]:
            if v is UNKNOWN:
                return UNKNOWN
            v = v[env[i]]
        return v
    if op in ("all", "some", "sum", "prod", "allIn", "someIn", "sumIn"):
        var, axis = a[:2]
        if op.endswith("In"):
            parent = a[2]
            indexes = subsets[(axis, env["#" + parent])][env[parent]]
        else:
            indexes = range(len(axes[axis]))
        values = [
            evaluate(a[-1], axes, fields, {**env, var: i, "#" + var: axis}, subsets)
            for i in indexes
        ]
        if op.startswith("all"):
            return truth_and(values)
        if op.startswith("some"):
            return truth_or(values)
        if UNKNOWN in values:
            return UNKNOWN
        return (
            reduce(mul, values, Fraction(1))
            if op == "prod"
            else sum(values, Fraction(0))
        )
    if op == "size":
        return Fraction(len(axes[a[0]]))
    if op == "indexValue":
        return Fraction(axes[env["#" + a[0]]][env[a[0]]])
    if op == "idxEq":
        return env[a[0]] == env[a[1]]
    if op == "bool":
        return a[0]
    if op == "rat":
        return Fraction(*a)
    if op == "true":
        return True
    if op in ("if", "ifProp", "implies"):
        test = evaluate(a[0], axes, fields, env, subsets)
        if test is not UNKNOWN:
            if op == "implies" and not test:
                return True
            return evaluate(
                a[1] if test or op == "implies" else a[2], axes, fields, env, subsets
            )
    vs = [evaluate(x, axes, fields, env, subsets) for x in a]
    if op == "and":
        return truth_and(vs)
    if op == "or":
        return truth_or(vs)
    if op == "not":
        return UNKNOWN if vs[0] is UNKNOWN else not vs[0]
    if op == "implies":
        return truth_or([UNKNOWN if vs[0] is UNKNOWN else not vs[0], vs[1]])
    if op in ("if", "ifProp"):
        return (
            (vs[1] if vs[0] else vs[2])
            if vs[0] is not UNKNOWN
            else (vs[1] if vs[1] == vs[2] else UNKNOWN)
        )
    if UNKNOWN in vs:
        return UNKNOWN
    x = vs[0]
    y = vs[1] if len(vs) > 1 else None
    if op == "eq":
        return x == y
    if op == "lt":
        return x < y
    if op == "le":
        return x <= y
    if op == "gt":
        return x > y
    if op == "ge":
        return x >= y
    if op == "binary":
        return x in (0, 1)
    if op == "nat":
        return x >= 0 and x == int(x)
    if op == "add":
        return sum(vs)
    if op == "mul":
        return reduce(mul, vs)
    if op == "sub":
        return x - y
    if op == "min":
        return min(vs)
    if op == "div":
        return Fraction(x) / Fraction(y) if y else UNKNOWN
    raise ValueError("Exact witness interpreter does not support " + op)


def point(pid):
    if pid == "P0015":
        values = dict(
            p=1,
            ell=0,
            W=1,
            I_omega=False,
            R_assoc=True,
            R_in=False,
            R_ns=False,
            A=False,
            f=0,
            v=0,
            beta=0,
            alpha=0,
            c=0,
            x=1,
            y=0,
            a=0,
            b=0,
            z=0,
        )
        # Original (4)-(10): the unique master covers the one route via the
        # union of associated routes, even though it is inactive in this scenario.
        # No nonscheduled, insertable, active or linked routes need service.
        ref = (
            values["p"] == 1
            and values["x"] <= values["W"]
            and values["R_assoc"] * values["x"] == 1
            and not any(
                values[k] for k in ("I_omega", "R_ns", "R_in", "A", "y", "a", "b", "z")
            )
        )
        return dict(I=1, Omega=1, Rall=1), values, {}, ref, "forward", []
    if pid == "P0057":
        values = dict(
            y0=0,
            x0=0,
            min_up=1,
            min_down=1,
            min_output=0,
            max_output=2,
            normal_ramp=2,
            transition_ramp=2,
            fuel_limit=2,
            duration=1,
            price=0,
            on_cost=0,
            start_cost=0,
            stop_cost=0,
            point_output=[1, 2],
            point_cost=[0, 0],
            y=0,
            u=0,
            x=0,
            cf=None,
        )
        # The first segment extends left. At u=-1, the abscissa is 0 and cost
        # is 0. The unit stays off; commitment, ramp and fuel rows all hold.
        u = Fraction(-1)
        xp, yp = values["point_output"], values["point_cost"]
        ref = (
            values["duration"] > 0
            and xp[0] < xp[1]
            and (1 - u) * xp[0] + u * xp[1] == values["x"]
            and (1 - u) * yp[0] + u * yp[1] == 0
            and all(values[k] == 0 for k in ("x", "x0", "y", "y0", "u"))
            and min(
                values[k]
                for k in (
                    "fuel_limit",
                    "normal_ramp",
                    "transition_ramp",
                    "min_output",
                    "max_output",
                )
            )
            >= 0
        )
        return dict(T=1, K=2), values, {("K", "T"): [[0, 1]]}, ref, "forward", ["cf"]
    if pid == "P0432":
        values = dict(
            n=1, m=1, s=1, c=0, A=0, xi=0, S=False, p=1, epsilon=0, x=0, v=0, z=1
        )
        # The fixed model requires every retained scenario to demand a component.
        ref = values["p"] == 1 and 0 <= values["epsilon"] < 1 and values["S"]
        return dict(J=1, K=1, I=1), values, {}, ref, "domain", []
    spec = FIXTURES[pid]
    if "domain_probe" in spec:
        rule = spec["domain_probe"]
        sizes = {a: 1 for a in spec["axes"].values()}
        values = {
            f["role"]: (False if f["sort"] in ("bool", "prop") else 0)
            for f in spec["fields"].values()
        }
        values.update(rule["overrides"])
        v = values[rule["field"]]
        condition = rule["condition"]
        if condition == "nonnegative":
            ref = v >= 0
        elif condition == "single_probability":
            ref = v == 1
        elif condition == "diagonal_false":
            ref = v is False
        else:
            raise ValueError("Unregistered rule")
        return sizes, values, {}, ref, "domain", []
    raise KeyError(pid)


def refute(pid, doc, folder):
    spec = FIXTURES[pid]
    refhash = sha256(
        (folder / "mathematical_model.tex").read_bytes().replace(b"\r\n", b"\n")
    ).hexdigest()
    if refhash != spec["reference_sha256"]:
        return None
    formal = (
        folder / "lean" / spec["formal_source"]
        if spec["formal_source"] == "WholeReference.lean"
        else Path(__file__).resolve().parents[1]
        / "evaluation"
        / pid
        / spec["formal_source"]
    )
    if (
        not formal.is_file()
        or sha256(formal.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        != spec["formal_sha256"]
    ):
        return None
    # Use content-based role binding; equivalent renamings of local ids are supported.
    axis = {k: spec["axes"].get(v) for k, v in doc["axes"].items()}
    sizes, values, subsets, reference, direction, free = point(pid)
    if (
        None in axis.values()
        or set(axis.values()) != set(sizes)
        or len(axis) != len(sizes)
    ):
        return None
    local_sizes = {k: sizes[v] for k, v in axis.items()}
    inv = {v: k for k, v in axis.items()}
    data = {}
    used = set()
    for sym in doc["symbols"]:
        if "domain_probe" in spec and sym["kind"] == "decision":
            continue
        rule = spec["fields"].get(sym["meaning"])
        if (
            not rule
            or [axis[k] for k in sym["axes"]] != rule["axes"]
            or (rule["kind"], rule["sort"]) != (sym["kind"], sym["sort"])
        ):
            return None
        role = rule["role"]
        if role in used:
            return None
        used.add(role)
        v = values[role]
        v = UNKNOWN if role in free else v

        def tensor(depth, ix):
            if depth == len(rule["axes"]):
                if isinstance(v, list):
                    return v[ix[-1]]
                return v
            return [
                tensor(depth + 1, ix + [i]) for i in range(sizes[rule["axes"][depth]])
            ]

        data[sym["id"]] = tensor(0, [])
    if used != set(values):
        return None
    subsets = {(inv[a], inv[b]): v for (a, b), v in subsets.items()}
    try:
        checks = {
            r["id"]: evaluate(
                r["expr"],
                {a: list(range(n)) for a, n in local_sizes.items()},
                data,
                {},
                subsets,
            )
            for r in doc["formulas"]
            if r["kind"] == "input"
        }
        if not all(v is True for v in checks.values()):
            return None
        violations = [
            r["id"]
            for r in doc["formulas"]
            if direction == "forward"
            and r["kind"] == "constraint"
            and evaluate(
                r["expr"],
                {a: list(range(n)) for a, n in local_sizes.items()},
                data,
                {},
                subsets,
            )
            is False
        ]
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError):
        return None
    if not (
        (direction == "domain" and reference is False)
        or (direction == "forward" and reference is True and violations)
    ):
        return None
    return dict(
        whole="not-graded",
        stage="finite-mathematical-counterexample",
        reason=spec["reason"],
        witness=dict(
            axis_sizes=sizes,
            coordinates=values,
            unfixed_auxiliary=free,
            accepted_candidate_input_rows=list(checks),
            false_candidate_constraints=violations,
            reference_location=spec["location"],
            reference_sha256=refhash,
            formal_source_sha256=spec["formal_sha256"],
            reference_fact=reference,
            direction=direction,
        ),
    )
