"""Independent P0519 scoring, without reference policies or supplied objective values.

all_policy_orders[i] is the actual order at inventory i/grid_denominator.
At stocks outside the grid or table the order is zero. Demand comes after ordering and the
order arrives one period later. The two reported scores are separate.
"""

import ast
import re
from decimal import Decimal
from bisect import bisect_right
from fractions import Fraction as F
from heapq import heappush, heappop
from math import inf, nextafter


def _require(test, why):
    if not test:
        raise ValueError(why)


def _rational(x):
    """Interpret decimal numerals as written. No rounding to a nearby policy."""
    _require(type(x) in (int, float, str, F, Decimal), "Expected a number or fraction")
    if isinstance(x, str):
        x = x.strip()
        _require(len(x) <= 1000 and re.fullmatch(_NUMBER, x), "Malformed number or fraction")
        exp = re.search(r"[eE]([+-]?\d+)", x)
        _require(exp is None or abs(int(exp[1])) <= 1000, "Exponent outside supported range")
        x = re.sub(r"\s*/\s*", "/", x)
    return F(str(x)) if type(x) is float else F(x)


_NUMBER = r"[+-]?(?:\d+\s*/\s*\d+|(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)"


def _supported(ok, why):
    if not ok:
        raise NotImplementedError(why)


def _target(v, declared=None):
    """Read a scalar or a checked pair of exact and rounded representations."""
    value = v.get("pil_target")
    precise = v.get("pil_target_exact")
    rounded = v.get("pil_target_approx")
    exact = [_rational(precise)] if precise is not None else []
    decimals = []

    if isinstance(value, dict):
        _supported(
            set(value) <= {"exact", "approx", "value", "decimal", "fraction"},
            "Unknown fields in PIL target",
        )
        exact.extend(_rational(value[k]) for k in ("exact", "fraction") if value.get(k) is not None)
        decimals.extend(value[k] for k in ("value", "approx", "decimal") if value.get(k) is not None)
    elif value is not None:
        decimals.append(value)
    decimals.extend(x for x in (declared, rounded) if x is not None)
    # Either the scalar field or the rule may contain the precise fraction.
    exact.extend(_rational(x) for x in decimals if "/" in str(x))
    _require(exact or decimals, "Missing PIL target")
    target = exact[0] if exact else _rational(decimals[0])
    _require(
        all(x == target for x in exact) and target >= 0, "Invalid or conflicting exact PIL targets"
    )
    for val in decimals:
        q = _rational(val)
        if q == target:
            continue
        # An explicit fractional declaration is exact. If both a fraction and
        # a rounded decimal are supplied, require agreement to the last digit
        # of the decimal or to one binary64 rounding unit.
        _require(q >= 0 and "/" not in str(val), "Conflicting PIL fractions")
        number = Decimal(str(val))
        places = number.as_tuple().exponent
        allowance = max(F(10) ** places / 2 if places < 0 else F(0), abs(target) / 2**52)
        _require(abs(q - target) <= allowance, "Rounded PIL target disagrees with exact value")
    return target


def _rule_text(raw):
    if raw is None:
        return ""
    _supported(isinstance(raw, str), "Expected a named rule or a supported policy expression")
    _supported(len(raw) <= 4000, "Rule exceeds the supported expression length")
    return " ".join(raw.lower().replace("−", "-").replace("×", "*").split()).rstrip(". ")


def _review(text):
    return re.sub(
        r"^at (?:every|each) (?:review(?: from t\s*=\s*0)?|t\s*>=\s*0)"
        r",?\s*(?:with (?:stock|inventory) [ix] after receipt,\s*)?",
        "",
        text,
    )


def _stock_rule(v, d, n):
    """Match a stock lookup, its index domain and its zero extension.

    Explicit integer indices denote stock in actual units. A denominator
    other than one therefore requires a grid rule, not integer-stock text.
    """
    raw = v.get("all_policy_rule")
    if isinstance(raw, dict):
        _supported(
            "type" in raw and set(raw) <= {"type", "grid_denominator", "default_order"},
            "Unknown stock-table attributes",
        )
        _supported(
            _rational(raw.get("grid_denominator", d)) == d
            and _rational(raw.get("default_order", 0)) == 0,
            "Grid or off-table rule differs from the stock table",
        )
        raw = raw["type"]
        _supported(bool(raw), "Missing stock rule type")
    text = _rule_text(raw)
    if text in ("", "stock_table", "stock_grid", "stock_indexed_table", "all_policy_orders", "table"):
        return
    body = _review(text)
    lookup = re.fullmatch(
        r"(?:use|order)\s+(?:all_policy_orders|table)\[\s*([ix])\s*\]\s+"
        r"(?:at|for|if)\s+(.+?)(?:\s*[,;]\s*|\s+and\s+)"
        r"(?:otherwise\s+(?:order\s+)?(?:0|zero)|(?:order\s+)?(?:0|zero)\s+otherwise)",
        body,
    )
    _supported(lookup and d == 1, "Unsupported stock lookup or off-grid behavior")
    symbol, domain = lookup.groups()
    domain = re.sub(r"\s*\(zero-based\)$", "", domain)
    match = re.fullmatch(
        rf"(?:integer (?:stock|inventory) {symbol}|{symbol} is an integer(?: index)?)"
        rf" in (?:(?:the |the stated )?table|0\s*\.\.\s*(\d+))",
        domain,
    )
    _supported(
        match and (match[1] is None or int(match[1]) == n - 1),
        "Stock indices do not match the declared table",
    )


def _loss_coefficients(node, target, P):
    """Coefficients of 1, x, (x-1)^+, (x-2)^+ on nonnegative stocks.

    Only the elementary linear grammar below is accepted. No caller
    expression is executed. The outer nonnegative projection is separate.
    """
    basis = (F(1), F(0), F(0), F(0))
    unit = (F(0), F(1), F(0), F(0))
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return (F(node.value), *basis[1:])
    if isinstance(node, ast.Name):
        if node.id in ("u", "pil_target"):
            return (target, *basis[1:])
        if node.id in ("x", "i"):
            return unit
        if node.id == "_projected":
            return (F(0), *P)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return tuple(-x for x in _loss_coefficients(node.operand, target, P))
    if isinstance(node, ast.BinOp):
        a = _loss_coefficients(node.left, target, P)
        b = _loss_coefficients(node.right, target, P)
        if isinstance(node.op, ast.Add):
            return tuple(x + y for x, y in zip(a, b))
        if isinstance(node.op, ast.Sub):
            return tuple(x - y for x, y in zip(a, b))
        if isinstance(node.op, ast.Mult):
            if not any(a[1:]):
                return tuple(a[0] * x for x in b)
            if not any(b[1:]):
                return tuple(b[0] * x for x in a)
        if isinstance(node.op, ast.Div) and not any(b[1:]) and b[0]:
            return tuple(x / b[0] for x in a)
    if _max_pair(node):
        z = (F(0),) * 4
        a, b = (_loss_coefficients(arg, target, P) for arg in node.args)
        if b == z:
            a, b = b, a
        if a == z and b[1:] == unit[1:] and -b[0] in (0, 1, 2):
            return tuple(F(i == 1 - b[0]) for i in range(4))
    raise NotImplementedError("Unsupported expression in projected inventory rule")


def _max_pair(node):
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "max"
        and len(node.args) == 2
        and not node.keywords
    )


def _pil_rule(v, P):
    raw = v.get("pil_rule")
    declared = None
    if isinstance(raw, dict):
        _supported(
            "type" in raw and set(raw) <= {"type", "target"},
            "Unknown projected inventory rule attributes",
        )
        declared = raw.get("target")
        raw = raw["type"]
        _supported(bool(raw), "Missing projected inventory rule type")
    text = _rule_text(raw)
    # An optional explicit U declaration may carry higher precision than
    # the scalar field. Check both before using the precise declaration.
    declaration = re.match(
        rf"^(?:use (?:the )?(?:(?:single|fixed) )?(?:target )?)?u\s*=\s*({_NUMBER})"
        r"(?:\s*\(pil_target (?:gives|is) (?:its |the )?decimal approximation\))?"
        r"(?:[.;]\s+|$)",
        text,
    )
    if declaration:
        declared = declaration[1]
        text = text[declaration.end() :]
    target = _target(v, declared)
    if text in (
        "",
        "pil",
        "fixed_pil",
        "constant_pil",
        "fixed_target_pil",
        "projected_inventory_level",
    ):
        return target

    body = re.sub(r"^(?:order\s+|q\s*=\s*)", "", _review(text))
    body = re.sub(
        r"(?:\s+at (?:stock|inventory) [ix]|,\s*after receipt and before current demand)$", "", body
    )
    body = re.sub(r"\s+", "", body)
    _supported("_projected" not in body, "Use an explicit expected leftover expression")
    body = re.sub(
        r"sum_d(?:pr\(d=d\)|p\(d\)|pr\(d\)|masses\[d\])\*max\(([ix])-d,0\)", "_projected", body
    )

    # Preserve each decimal constant exactly before parsing the syntax tree.
    def fraction_literal(m):
        q = _rational(m[0])
        return f"({q.numerator}/{q.denominator})"

    body = re.sub(r"(?<![\w.])(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?", fraction_literal, body)
    try:
        tree = ast.parse(body, mode="eval").body
        _supported(_max_pair(tree), "Expected max(0,U-expected_leftover)")
        a, b = (_loss_coefficients(arg, target, P) for arg in tree.args)
    except (SyntaxError, RecursionError) as exc:
        raise NotImplementedError("Cannot parse the projected inventory rule") from exc
    expected = (target, *(-p for p in P))
    _supported(
        (not any(a) and b == expected) or (not any(b) and a == expected),
        "PIL expression differs from the input demand projection",
    )
    return target


def _law(d):
    _require(
        d["lead_time"] == 1
        and d["demand"] == [0, 1, 2]
        and d.get("scope", "long_run_continuous") == "long_run_continuous"
        and d.get("initial_inventory", 0) == 0
        and d.get("demand_process", "iid") == "iid"
        and d.get("order_domain", "nonnegative_real") == "nonnegative_real"
        and not ({"horizon", "order_cap"} & d.keys()),
        "Only the empty-start, iid, one-period long-run problem is supported",
    )
    P = tuple(map(_rational, d["masses"]))
    h, p = _rational(d["holding"]), _rational(d["lost"])
    _require(
        len(P) == 3 and min(P) > 0 and sum(P) == 1 and min(h, p) > 0, "Invalid demand law or costs"
    )
    return P, h, p


def _classes(trans):
    """Closed strongly connected components of the reachable graph."""
    seen, finish = set(), []
    reverse = {i: [] for i in trans}
    for i, dest in trans.items():
        for j in dest:
            reverse[j].append(i)
    for root in trans:
        if root in seen:
            continue
        todo = [(root, False)]
        while todo:
            i, done = todo.pop()
            if done:
                finish.append(i)
            elif i not in seen:
                seen.add(i)
                todo.append((i, True))
                todo.extend((j, False) for j in trans[i] if j not in seen)
    seen.clear()
    for root in reversed(finish):
        if root in seen:
            continue
        todo, component = [root], set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            component.add(i)
            todo.extend(reverse[i])
        if all(j in component for i in component for j in trans[i]):
            yield component


def _reduce(rows, keep, charge=None):
    """Eliminate every interior state except keep, leaving exit states untouched.

    Entering y with probability r adds r/(1-Pyy) expected visits. Transfer
    both transition probabilities and accumulated charge/time accordingly.
    A closed class reduces to a return cycle at keep, a transient set to
    the probabilities of entering terminal classes.
    """
    pred = {i: set() for i in rows}
    for i, dest in rows.items():
        for j in dest:
            if j in pred:
                pred[j].add(i)
    if charge is not None:
        cost = {i: charge[i] for i in rows}
        time = dict.fromkeys(rows, F(1))
    heap = []

    def schedule(i):
        if i != keep and i in rows:
            heappush(heap, (len(pred[i]) * len(rows[i]), i))

    for i in rows:
        schedule(i)
    work = 0
    while len(rows) > 1:
        _, y = heappop(heap)
        if y not in rows:
            continue
        exits = rows.pop(y)
        enter = pred.pop(y)
        enter.discard(y)
        denom = 1 - exits.pop(y, 0)
        _require(denom > 0, "Closed state cannot be eliminated")
        work += len(enter) * len(exits)
        if work > 2_000_000:
            raise NotImplementedError("Sparse exact elimination exceeds local work budget")
        for j in exits:
            if j in pred:
                pred[j].remove(y)
        for i in enter:
            row = rows[i]
            mult = row.pop(y) / denom
            for j, prob in exits.items():
                row[j] = row.get(j, 0) + mult * prob
                if j in pred:
                    pred[j].add(i)
            if charge is not None:
                cost[i] += mult * cost[y]
                time[i] += mult * time[y]
            schedule(i)
        for j in exits:
            schedule(j)
    row = rows[keep]
    if charge is not None:
        _require(row == {keep: 1}, "Return probability is not one")
        return cost[keep] / time[keep]
    denom = 1 - row.pop(keep, 0)
    _require(denom > 0 and sum(row.values()) == denom, "Invalid hitting probabilities")
    return {j: p / denom for j, p in row.items()}


def _inventory(law, v):
    P, h, p = law
    d = _rational(1 if v.get("grid_denominator") is None else v["grid_denominator"])
    _require(d >= 1 and d.denominator == 1, "Expected a positive integer grid denominator")
    d = int(d)
    orders = v["all_policy_orders"]
    _require(isinstance(orders, list) and orders, "Supply a nonempty stock-indexed order table")
    _stock_rule(v, d, len(orders))
    units = []
    for i, val in enumerate(orders):
        q = _rational(val)
        _require(q >= 0, f"Negative order at index {i}")
        units.append(q * d)

    # Only positive-probability reachable states matter. Nonnegative stock
    # never exceeds max_i(i+units[i])/d since all later orders vanish.
    todo, trans, charge = [0], {}, {}
    while todo:
        i = todo.pop()
        if i in trans:
            continue
        if len(trans) >= 50000:
            raise NotImplementedError("Reachable chain exceeds local exact solver capacity")
        qty = units[int(i)] if i.denominator == 1 and i < len(units) else 0
        dest = trans[i] = {}
        cost = F(0)
        for k, prob in enumerate(P):
            delta = i - k * d
            j = max(0, delta) + qty
            dest[j] = dest.get(j, 0) + prob
            cost += prob * (h * max(0, delta) + p * max(0, -delta)) / d
            if j not in trans:
                todo.append(j)
        charge[i] = cost
    classes, belongs, rate = {}, {}, {}
    for component in _classes(trans):
        key = min(component)
        classes[key] = len(component)
        belongs.update(dict.fromkeys(component, key))
        rate[key] = _reduce({i: trans[i].copy() for i in component}, key, charge)
    if 0 in belongs:
        weights = {belongs[0]: F(1)}
    else:
        rows = {}
        for i, dest in trans.items():
            if i in belongs:
                continue
            row = rows[i] = {}
            for j, prob in dest.items():
                key = belongs.get(j, j)
                row[key] = row.get(key, 0) + prob
        weights = _reduce(rows, 0)
    _require(
        weights.keys() == classes.keys()
        and all(w > 0 for w in weights.values())
        and sum(weights.values()) == 1,
        "Incorrect absorption probabilities",
    )
    avg = sum(w * rate[k] for k, w in weights.items())
    details = [
        dict(min_stock=str(F(k, d)), states=classes[k], probability=str(weights[k]), cost=str(rate[k]))
        for k in sorted(weights)
    ]
    return dict(
        verified=True,
        scope="long_run_expected_cost_per_period_all_policies",
        method="exact_reachable_class_renewal",
        exact=str(avg),
        value=float(avg),
        grid_denominator=d,
        reachable_states=len(trans),
        transient_states=len(trans) - len(belongs),
        recurrent_classes=details,
    )


def _positive_shift(P, t):
    """Exact enclosures for E[(2-I)^+] when 0<=t=U+mu-3<1.

    After one step, s=(2-I)^+ lies in [0,1-t]. Its maps for demands 0,1,2
    are 0, (c*s-t)^+, 1-t-(1-c)*s. Write m=E s, R(k)=E[(s-k)^+]
    for any subsequential expected time average. Then
    R(k)=c*(1-t-k)-c*(1-c)*m+bc*R((k+t)/c)+c*(1-c)*R((1-t-k)/(1-c)).
    At most one child is nonzero. Bound the last term by its range.
    """
    a, b, c = P
    A = D = k = F(0)
    w = F(1)
    limit = 1 - t
    for _ in range(40):
        A += w * c * (limit - k)
        D += w * c * (1 - c)
        if k + t < c * limit:
            k = (k + t) / c
            w *= b * c
        elif k > c * limit:
            k = (limit - k) / (1 - c)
            w *= c * (1 - c)
        else:
            return A / (1 + D), A / (1 + D)
        if k == 0:
            return A / (1 + D - w), A / (1 + D - w)
    return A / (1 + D), (A + w * (limit - k)) / (1 + D)


def _compress(xs, ys, tolerance):
    """Keep a line segment only while its error at every old knot is bounded."""
    chosen, i = [0], 0
    low = high = None
    for j in range(1, len(xs)):
        dx = xs[j] - xs[i]
        slope = (ys[j] - ys[i]) / dx
        if low is not None and not low <= slope <= high:
            chosen.append(j - 1)
            i = j - 1
            dx = xs[j] - xs[i]
            slope = (ys[j] - ys[i]) / dx
            low = high = None
        err = tolerance / dx
        low = slope - err if low is None else max(low, slope - err)
        high = slope + err if high is None else min(high, slope + err)
    chosen.append(len(xs) - 1)
    return [xs[i] for i in chosen], [ys[i] for i in chosen]


def _general_loss(P, U):
    """Enclose long-run expected lost sales for arbitrary nonnegative targets.

    Work on [0,2] since both the immediate lost sales and the next stock map
    saturate at 2. Clamp also below zero for unreachable initial points.
    The true path stays in G(I)<=U by monotonicity and the 1-Lipschitz
    property of G(x)=E[(x-D)^+]. Every map is piecewise affine on [0,1]
    and [1,2], including the clamps at the endpoints of the output range.
    Iterate the transition operator on the loss function. Its exact knots
    are among preimages of the preceding knots plus 0,1,2. Rounding at
    these knots and linear compression introduce uniform errors that add
    under the nonexpansive operator. The resulting bounds on the n-step
    expectations apply at every date after n steps, hence to the average.
    """
    a, b, c = P
    slopes = ((1 - a, -a, -a), (c, c, c - 1))
    knots = ((U, U, U), (U + 1 - a, U - a, U - a))
    xs, ys = [F(0), F(1), F(2)], [b + 2 * c, c, F(0)]
    scale = 10**17
    tol = F(1, 10**14)
    for n in range(1, 52):
        if len(xs) > 50000:
            # Earlier uniform bounds remain valid if refinement is stopped.
            break
        nodes = {F(0), F(1), F(2)}
        for j in (0, 1):
            for base, slope in zip(knots[j], slopes[j]):
                for z in xs:
                    u = (z - base) / slope
                    if 0 < u < 1:
                        nodes.add(j + u)

        def value(z):
            if z <= 0:
                return ys[0]
            if z >= 2:
                return ys[-1]
            i = bisect_right(xs, z) - 1
            return ys[i] + (ys[i + 1] - ys[i]) * (z - xs[i]) / (xs[i + 1] - xs[i])

        nx = sorted(nodes)
        ny = []
        for x in nx:
            j = int(x >= 1)
            v = sum(w * value(base + slope * (x - j)) for w, base, slope in zip(P, knots[j], slopes[j]))
            ny.append(F(v * scale // 1, scale))
        xs, ys = _compress(nx, ny, tol)
        error = n * (tol + F(1, scale))
        lo, hi = max(F(0), min(ys) - error), min(b + 2 * c, max(ys) + error)
        if hi - lo < F(1, 10**11):
            break
    return lo, hi


def _pil(law, v):
    P, h, p = law
    a, b, c = P
    mu = b + 2 * c
    U = _pil_rule(v, P)
    _require(U >= 0, "Negative PIL target")
    t = U + mu - 3
    if U == 0:
        lo = hi = mu
        method = "empty"
    elif t >= 1:
        lo = hi = F(0)
        method = "no_lost_sales"
    elif t >= 0:
        l, u = _positive_shift(P, t)
        lo, hi = c * l, c * u
        method = "shortfall_recursion"
    else:
        lo, hi = _general_loss(P, U)
        method = "piecewise_linear_expectation_enclosure"
    # E[I]=U from period 1 onward. The charge identity is exact.
    lo = h * (U - mu) + (h + p) * lo
    hi = h * (U - mu) + (h + p) * hi
    lo = max(F(0), lo)
    _require(0 <= lo <= hi, "Inconsistent PIL enclosure")
    return dict(
        verified=True,
        scope="long_run_expected_cost_per_period_fixed_PIL",
        target=str(U),
        method=method,
        lower_exact=str(lo),
        upper_exact=str(hi),
        lower=nextafter(float(lo), -inf),
        upper=nextafter(float(hi), inf),
    )


def evaluate(data, variables):
    """Score declared controls independently. No inferred decision or optimality label."""
    law = _law(data)
    _require(isinstance(variables, dict), "Supply a variables object")
    result = {"objective_sense": "min"}
    for key, func in (("all_policy", _inventory), ("pil", _pil)):
        try:
            known = {
                "grid_denominator",
                "all_policy_orders",
                "all_policy_rule",
                "pil_target",
                "pil_target_exact",
                "pil_target_approx",
                "pil_rule",
            }
            extra = set(variables) - known
            prefix = "pil_" if key == "all_policy" else "all_policy_"
            _supported(
                all(str(k).startswith(prefix) for k in extra),
                "Additional control fields require a separate rule evaluator",
            )
            result[key] = func(law, variables)
        except (ValueError, TypeError, ArithmeticError, KeyError, NotImplementedError) as exc:
            result[key] = dict(verified=False, error=str(exc), reason_type=type(exc).__name__)
    return result
