"""Small-domain proposals for Lean's input-admission proof.

Read only trusted reference declarations. The search is deliberately incomplete:
even a matching comparison can be conditional or refer to a sum. Neither success
nor failure here is a verdict. Each witness must elaborate and pass Lean's
independent proof of the *original* accepts predicate before it can be used.
"""
from __future__ import annotations

import operator
import re
from typing import NamedTuple


class _Field(NamedTuple):
    name: str
    args: tuple[str, ...]
    result: str


def _unparen(t):
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        depth = 0
        for i, c in enumerate(t):
            depth += (c == "(") - (c == ")")
            if depth == 0:
                break
        if i != len(t) - 1:
            break
        t = t[1:-1].strip()
    return t


def _field(name, t):
    args = []
    t = _unparen(t)
    while "→" in t:
        depth = 0
        for i, c in enumerate(t):
            depth += (c == "(") - (c == ")")
            if c == "→" and depth == 0:
                args.append(_unparen(t[:i]))
                t = _unparen(t[i+1:])
                break
        else:
            break
    return _Field(name, tuple(args), t)


def _fields(source, struct, prefix):
    m = re.search(r"(?m)^structure " + struct + r"\b[^\n]*where[ \t]*\n((?:[ \t].*\n|\n)*)", source)
    fields = []
    if m:
        for line in m[1].splitlines():
            if not line.strip():
                continue
            f = re.fullmatch(r"\s+(\w+)\s*:\s*(.+)", line)
            if not f:
                return []
            fields.append(_field(prefix + "." + f[1], f[2]))
    return fields


def _resolve(f, aliases):
    """Expand simple closed / unary abbreviations in function result types."""
    for _ in range(4):
        app = re.fullmatch(r"(\w+)(?: (p|\d{1,3}))?", f.result)
        if not app or app[1] not in aliases:
            break
        name, body = aliases[app[1]]
        if name and app[2]:
            body = re.sub(r"\b" + name + r"\b", app[2], body)
        new = _field(f.name, body)
        f = _Field(f.name, f.args + new.args, new.result)
    # A fixed positive summand gives a sound lower bound on a Fin dimension.
    m = re.fullmatch(r"Fin\s+\((?:p\.\w+\s*\+\s*)+(\d{1,3})\)", f.result)
    if m:
        f = f._replace(result="Fin " + m[1])
    # For a sum-valued field the left branch suffices if we can also
    # constrain its index bound. No alias names enter the generated term.
    if " ⊕ " in f.result:
        left = f.result.split(" ⊕ ", 1)[0]
        if left.endswith(" p"):
            left = aliases.get(left[:-2], ("", left))[1]
    elif m := re.fullmatch(r"Sum\s+\((Fin p\.\w+)\)\s+.+", f.result):
        left = m[1]
    else:
        return f
    if re.fullmatch(r"Fin p\.\w+", left):
        f = f._replace(result="inl " + left)
    return f


def _admission(source):
    m = re.search(r"\baccepts\s*:=\s*(.*?)\s+feasible\s*:=", source, re.S)
    if not m:
        return ""
    expr = m[1]
    # Include the definitions of directly referenced predicates.
    for fn in re.finditer(r"(?m)^(?:private )?(?:noncomputable )?def (\w+)\b[^\n]*\n(?:[ \t].*\n|\n)*", source):
        if re.search(r"(?<![.\w])" + fn[1] + r"\b", expr):
            expr += "\n" + fn[0].partition(":=")[2]
    return re.sub(r"\b(?:by|classical|exact)\b", "", expr)


# Every numeric domain element is stored in half-units to represent strict
# intervals such as 0 < x < 1 without float arithmetic.
_OPS = {"<": operator.lt, ">": operator.gt, "≤": operator.le, "≥": operator.ge,
        "=": operator.eq, "≠": operator.ne}
_REAL = ("ℝ", "Real", "ℚ", "Rat")
_NAT = ("Nat", "ℕ")
_INT = ("Int", "ℤ")
_DOM = (0, 2, 4, 6, 8, 1, 3, -2)


def _key(f, b):
    return f.name + (" " + b if f.args[-1:] == ("Bool",) else "")


def _comparisons(expr, domains):
    def atom(s):
        s = s.strip()
        if re.fullmatch(r"\d{1,3}", s):
            return 2 * int(s)
        if s in ("false", "true"):
            return 2 * (s == "true")
        m = re.fullmatch(r"([pd]\.\w+|p)(?:\s+[\w.]+)*", s)
        if m:
            key = m[1]
            if key in domains:
                return key
            branch = key + " " + s.split()[-1]
            if branch in domains:
                return branch
        return None

    # In a guarded constraint A → B neither A nor B is an unconditional
    # bound. Remove parenthesized implications before splitting conjunctions.
    stack, spans = [], []
    for i, ch in enumerate(expr):
        if ch == "(":
            stack.append((i, False))
        elif ch == "→" and stack:
            stack[-1] = (stack[-1][0], True)
        elif ch == ")" and stack:
            start, guarded = stack.pop()
            if guarded:
                spans.append((start, i+1))
    chars = list(expr)
    for start, end in spans:
        chars[start:end] = [" "] * (end-start)
    expr = re.sub(r":\s*(?:ℝ|ℕ|Nat|Int|ℤ)\b", "", "".join(chars))
    expr = re.sub(r"[()]", " ", expr)
    for clause in re.split(r"∧|∨|,|=>|\n", expr):
        terms = re.split(r"([<>≤≥=≠])", clause)
        if len(terms) == 3:
            l, op, r = terms
            a, b = atom(l), atom(r)
            if a is not None and b is not None and a != b:
                yield a, _OPS[op], b
            elif op == "=" and isinstance(b, int) and l.count("+") == 1:
                x, y = map(atom, l.split("+"))
                if x in domains and y in domains and x != y:
                    yield x, lambda i, j, total=b: i + j == total, y
            elif op == "=" and a in domains and r.count("+") == 1:
                x, y = map(atom, r.split("+"))
                if x in domains and x != a and isinstance(y, int):
                    yield a, lambda i, j, offset=y: i == j + offset, x


def _solve(domains, constraints):
    """Prune unsupported values, then branch on the smallest remaining domain."""
    steps = 96

    def visit(ds):
        nonlocal steps
        steps -= 1
        if steps < 0:
            return None
        changed = True
        while changed:
            changed = False
            for a, op, b in constraints:
                x, y = ds.get(a, (a,)), ds.get(b, (b,))
                u = tuple(i for i in x if any(op(i, j) for j in y))
                v = tuple(j for j in y if any(op(i, j) for i in u))
                if not u or not v:
                    return None
                if u != x:
                    ds[a] = u
                    changed = True
                if v != y:
                    ds[b] = v
                    changed = True
        choices = [k for k in coupled if len(ds[k]) > 1]
        if not choices:
            return {k: vs[0] for k, vs in ds.items()}
        key = min(choices, key=lambda k: len(ds[k]))
        for value in ds[key]:
            result = visit({**ds, key: (value,)})
            if result is not None:
                return result
        return None

    both = {k for a, _, b in constraints if a in domains and b in domains for k in (a, b)}
    coupled = [k for k in domains if k in both]
    return visit(dict(domains))


def _bounds(t):
    t = t.removeprefix("inl ")
    m = re.fullmatch(r"Fin\s+(p\.\w+|p|\d{1,3})", t)
    if m:
        return 2 * int(m[1]) if m[1].isdigit() else m[1]
    return None


def _term(f, values, units, truth):
    t = f.result
    # Recurrence templates for natural-indexed sums and state transitions.
    # The corresponding recursor equations reduce definitionally in Lean.
    if t == "ℝ" and truth:
        if f.args == ("Nat", "Nat → ℝ"):
            return "(fun n g => Nat.rec (motive := fun _ => ℝ) 0 (fun i s => s + g i) n)"
        if f.args in (("ℝ", "Nat → (ℝ → ℝ)", "Nat"), ("ℝ", "Nat → ℝ → ℝ", "Nat")):
            return "(fun x g n => Nat.rec (motive := fun _ => ℝ) x (fun i s => g i s) n)"

    def number(key):
        value = values[key]
        if t == "Bool":
            return "true" if value else "false"
        if _bounds(t) is not None:
            val = "⟨" + str(value // 2) + ", by decide⟩"
            return "Sum.inl " + val if t.startswith("inl ") else val
        return str(value // 2) if value % 2 == 0 else f"({value} / 2)"

    args = ["_"] * len(f.args)
    if _key(f, "false") in values:
        body = number(_key(f, "false"))
        other = number(_key(f, "true"))
        if body != other:
            args[-1] = "b"
            body = f"if b then {other} else {body}"
    elif t == "_enum":
        body = "(by constructor)"
    elif t == "Type":
        body = "Unit"
    elif t in units or t == "Unit":
        body = "()"
    elif t == "Prop":
        body = "True" if truth else "False"
    elif t.startswith(("Set ", "Finset ")):
        body = "∅"
    elif t.startswith("Option "):
        body = "none"
    elif t.startswith("List "):
        body = "[]"
    else:
        raise ValueError("unsupported field type")
    return "(fun " + " ".join(args) + " => " + body + ")" if args else body


def _finite_patterns(data, expr, aliases):
    """Try nonconstant finite tables when bounds on a constant cannot suffice."""
    dims, terms = {}, {}
    has_sets = any(f.result.startswith("Finset ") for f in data)
    flat = " ".join(re.sub(r"[()]", " ", expr).split())
    for f in data:
        if not f.args:
            continue
        t = f.args[-1]
        if t.endswith(" p") and t[:-2] in aliases:
            t = aliases[t[:-2]][1]
        dim = _bounds(t)
        if dim is None:
            continue
        key = re.escape(f.name)
        # Try empty sets and indexing domains while keeping any domain
        # carrying a unit mass nonempty.
        if has_sets and len(f.args) == 1 and isinstance(dim, str) and re.search(
                r"∑ \w+, " + key + r" \w+ = 1\b", flat):
            dims[dim] = 2
        if len(f.args) != 1:
            continue
        if f.result in _REAL and re.search(
                r"\b(\w+) < (\w+) → " + key + r" \1 < " + key + r" \2\b", flat):
            terms[f.name] = "(fun i => (i.val : ℝ) + 1)"
        # A pair of unit counts on a finite index can use two distinct
        # representatives. Use an index table for numeric category labels.
        if not isinstance(dim, str):
            continue
        counts = re.findall(r"∑ [^,∧]+, if " + key + r" \w+ = (true|0|1)\b", flat)
        if f.result in _REAL and {"0", "1"}.issubset(counts):
            dims[dim] = 4
            terms[f.name] = "(fun i => (i.val : ℝ))"
        if f.result == "Bool" and "true" in counts:
            pair = re.search(key + r" \w+ = true → (d\.\w+) \w+ = false", flat)
            if pair and any(g.name == pair[1] and g.args == f.args and g.result == "Bool" for g in data):
                dims[dim] = 4
                terms[f.name] = "(fun i => decide (i.val = 0))"
                terms[pair[1]] = "(fun i => decide (i.val = 1))"
    return dims, terms


def _propose(params, data, expr, single, size, scalar, truth, pattern=None):
    domains, required = {}, []
    dims, terms = pattern or ({}, {})
    units = {f.name for f in params if f.result == "Type"}
    for f in params + data:
        if f.name in terms:
            continue
        t = f.result
        dim = _bounds(t)
        if t not in _NAT + _INT + _REAL + ("Bool",) and dim is None:
            continue
        order = size if f in params else scalar
        if t == "Bool":
            vs = (0, 2) if not scalar or pattern else (2, 0)
        else:
            vs = tuple(dict.fromkeys((order,) + _DOM))
            if t not in _REAL:
                vs = tuple(i for i in vs if i % 2 == 0)
            if t in _NAT or dim is not None:
                vs = tuple(i for i in vs if i >= 0)
        for branch in ("false", "true") if f.args[-1:] == ("Bool",) else ("",):
            k = _key(f, branch)
            domains[k] = (dims[k],) if k in dims else vs
            if dim is not None:
                if dim not in domains and not isinstance(dim, int):
                    return None
                required.append((k, operator.lt, dim))

    hints = list(_comparisons(expr, domains))
    values = _solve(domains, required + hints)
    if values is None:
        # Non-constant functions and guarded comparisons may conflict. Keep
        # typing obligations and try only unconditional-looking unary bounds.
        unary = [h for h in hints if isinstance(h[0], int) or isinstance(h[2], int)]
        values = _solve(domains, required + unary) or _solve(domains, required)
    if values is None:
        return None

    def record(fields):
        return "⟨" + ", ".join(terms.get(f.name) or _term(f, values, units, truth) for f in fields) + "⟩"

    p = _term(params[0], values, units, truth) if single else record(params)
    return p, record(data)


def candidates(reference, pid=None):
    """Return at most four concrete (GParam, GInput p) terms, independent of ID."""
    source = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", reference, flags=re.S))
    params = _fields(source, "Parameter", "p")
    single = re.search(r"(?m)^abbrev Parameter\s*:=\s*(Nat|Unit)\s*$", source)
    if single:
        params = [_field("p", single[1])]
    data = _fields(source, "Input", "d")
    if (params and not single and not data and all(f.result in _NAT and not f.args for f in params)
            and re.search(r"(?m)^abbrev Input\b", source)
            and re.search(r"\baccepts\s*:=\s*fun _ => True\b", source)):
        # An external record can consist entirely of maps with an empty
        # source. The constructor, index eliminations and admission are checked.
        return [("⟨" + ", ".join("0" for _ in params) + "⟩",
                 "(by constructor <;> exact fun i => Fin.elim0 i)")]
    if not params or not data:
        return []
    aliases = {name: (arg, body) for name, arg, body in re.findall(
        r"(?m)^abbrev (\w+)(?:\s+\((\w+) : (?:Parameter|Nat)\))?\s*:=\s*(.+)$", source)}
    data = [_resolve(f, aliases) for f in data]
    # A nullary first constructor is available via Lean's constructor tactic.
    enums = set(re.findall(r"(?m)^inductive (\w+) where\s*\|\s*\w+[ \t]*(?:\||$)", source))
    data = [f._replace(result="_enum") if f.result in enums else f for f in data]
    expr = _admission(source)
    pattern = _finite_patterns(data, expr, aliases)
    out = []
    for size, scalar, truth in ((2, 0, True), (0, 2, True), (2, 2, False), (4, 4, True)):
        try:
            if size == 4 and any(pattern):
                pair = _propose(params, data, expr, single, 0, 2, True, pattern)
            else:
                pair = _propose(params, data, expr, single, size, scalar, truth)
        except ValueError:
            return []
        if pair and pair not in out:
            out.append(pair)
    return out
