"""Score a stationary P0509 feedback rule without a reference solution.

Inputs to evaluate() are the instance object and the submitted variables.
Finite JSON numbers are interpreted by their decimal spelling. To preserve
all digits of JSON decimals use json.loads(..., parse_float=Decimal).

Certificate
-----------
Write d(x) for the actual service purchased and r(x)=p(x)d(x). On (0,H],
H=U(C)/c+C, let Kf(x)=lambda*integral_x^{x+d(x)} f(y)dy. No reachable
state exceeds H. The bounded solutions A=1+KA and B=lambda*r+KB exist
and are unique, since ||K^n|| <= (lambda H)^n/n!. In particular if a
function satisfies a lower or upper inequality almost everywhere then it
bounds the solution almost everywhere, by iteration of the positive K.

Let d0=d(0). The long-run rate is exactly

   g = (r(0) + integral_0^d0 B) / (1/lambda + integral_0^d0 A).

Indeed q=g*A-B satisfies q=g-lambda*r+Kq, and the ratio enforces
g=lambda*r(0)-Kq(0). The bounded absolutely continuous bias
V(x)=-integral_0^x q therefore has drift plus expected jump rate plus
payment rate equal to g, including at zero. The positive workload drains
at unit speed between Poisson arrivals, so a Lebesgue-null subset of
positive states has zero occupation and zero expected arrivals. This
also justifies using either one-sided integral equation at an isolated
positive breakpoint. The idle atom is evaluated separately. The chain
rule on each interarrival interval and Poisson compensation give
E[revenue up to T]=g*T+V(0)-E[V(X_T)]. No stationarity or simulation
assumption is needed. Replacing r(x) by d(x) gives B=A-1, hence a busy
fraction of lambda*integral_0^d0 A / (1+lambda*integral_0^d0 A) by
workload conservation.

For short piecewise constant rules the construction proposes local quartics.
Exact integer inequalities on all pieces of their integrated residuals certify the
bounds. For nonlinear prices and long price tables, a separate piecewise constant upper and
lower test bounds K using interval inclusion. Refinement intersects
independent valid enclosures.

Structured rule definitions
---------------------------
At workload zero quote idle_price. At positive workload either quote
busy_price or use prices on (0,breaks[0]], ..., (breaks[-1],infinity).
Alternatively provide polynomial_intervals, duration_slack, cutoff and
reject_price. Each polynomial row with upper endpoint r starts immediately
after the preceding endpoint l (initially zero). On (l,r] quote a-d where
d=sum_j coefficients[j]*T_j((2*w-l-r)/(r-l)), using first-kind Chebyshev
polynomials. Above the last upper through cutoff inclusive, quote a-d with
d=sqrt(2*c*w)+duration_slack. Above cutoff quote reject_price. This field
is a price, with the usual customer response. Structured fields define
the rule. An optional rule string is only a comment.
"""
from bisect import bisect_left, bisect_right
from decimal import Decimal
from fractions import Fraction as F
from math import comb, isqrt, inf, lcm, nextafter
import re

_SCOPE = "long_run_expected_revenue_per_minute"
_SCALE = 10**36
_L = 60                       # lcm(1,2,3,4,5)
_DEG = 4


class _OtherRule(ValueError):
    pass


def _number(v, name):
    if type(v) not in (int, float, Decimal, str, F):
        raise ValueError(f"{name} must be a finite number")
    if isinstance(v, str) and not re.fullmatch(
            r"[+-]?(?:(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?|[0-9]+/[0-9]+)", v):
        raise ValueError(f"{name} must be a finite decimal or rational")
    try:
        return F(str(v))
    except (ValueError, ZeroDivisionError, OverflowError) as exc:
        raise ValueError(f"{name} must be finite") from exc


def _law(data):
    a = _number(data["utility_linear_coefficient_eighths"], "utility") / 8
    cap = _number(data["service_cap_minutes"], "cap")
    rate = _number(data["arrival_rate_eighths"], "arrival rate") / 8
    c = _number(data["waiting_cost_quarter_units"], "waiting cost") / 4
    if not (a >= cap > 0 and c > 0 and rate > 0
            and _number(data.get("utility_quadratic", .5), "quadratic") == F(1, 2)
            and data.get("empty_initial_workload", True) is True
            and [_number(x, "price domain") for x in data.get("price_domain", [0, a])] == [0, a]):
        raise ValueError("Unsupported P0509 instance")
    return a, cap, rate, c


def _policy(law, v):
    a, cap, _, c = law
    if not isinstance(v, dict):
        raise ValueError("Expected a variables object")
    if "idle_price" not in v:
        raise _OtherRule("Missing idle_price or alternative policy representation")
    idle = _number(v["idle_price"], "idle_price")
    if v.get("busy_price") is not None:
        if v.get("breaks") is not None or v.get("prices") is not None:
            raise _OtherRule("Ambiguous busy-price representations")
        breaks, prices = [], [v["busy_price"]]
    elif "prices" in v and "breaks" in v:
        breaks, prices = v["breaks"], v["prices"]
    else:
        raise _OtherRule("Need busy_price or breaks plus prices")
    if not isinstance(breaks, list) or not isinstance(prices, list) or len(prices) != len(breaks)+1:
        raise ValueError("Expected len(prices) = len(breaks) + 1")
    cuts = [_number(x, "break") for x in breaks]
    prices = [_number(x, "price") for x in prices]
    if any(x <= y for x, y in zip(cuts, [0]+cuts)):
        raise ValueError("Breaks must be positive and strictly increasing")
    if not 0 <= idle <= a or any(not 0 <= p <= a for p in prices):
        raise ValueError("All prices must lie in [0,a], even on unreachable intervals")
    H = (a*cap - cap*cap/2)/c + cap
    # Store each right endpoint with the action on (previous, endpoint].
    pieces = []
    def add(end, d, p):
        if pieces and pieces[-1][1:] == (d, p):
            pieces.pop()
        pieces.append((end, d, p))

    x = F(0)
    for end, p in zip(cuts+[H], prices):
        end = min(end, H)
        d = min(cap, a-p)
        # Net utility zero is accepted. This includes a zero duration at idle.
        last = min(end, ((a-p)*d - d*d/2)/c)
        if last > x:
            add(last, d, p)
        if last < end:
            add(end, F(0), F(0))
        if end == H:
            break
        x = end
    return idle, min(cap, a-idle), pieces


def _inverse(degree, bernstein):
    """Integer numerator matrix and common denominator for interpolation."""
    rows = []
    for j in range(degree+1):
        t = F(j, degree)
        row = [t**k * (comb(degree, k)*(1-t)**(degree-k) if bernstein else 1)
               for k in range(degree+1)]
        rows.append(row + [F(j == k) for k in range(degree+1)])
    for j in range(degree+1):
        pivot = next(i for i in range(j, degree+1) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x-row[j]*y for x, y in zip(row, rows[j])]
    inv = [r[degree+1:] for r in rows]
    den = lcm(*(x.denominator for row in inv for x in row))
    return [[int(x*den) for x in r] for r in inv], den


_INTERP, _IDEN = _inverse(_DEG, False)
_BERN, _BDEN = _inverse(_DEG+1, True)
_ROW_NORM = [sum(map(abs, row)) for row in _BERN]


def _poly(coeff, n, d):
    """floor(P(n/d)), exactly, ascending monomials."""
    if n == 0:
        return coeff[0]
    if n == d:
        return sum(coeff)
    y, pow_d = coeff[-1], 1
    for z in reversed(coeff[:-1]):
        pow_d *= d
        y = y*n + pow_d*z
    return y // pow_d


def _primitive(q, suffix, h):
    # Local coordinate s=(right-x)/width. Integral from x to H in
    # units 1/(SCALE*L*D), where integer coordinates are in units 1/D.
    return (suffix, *(h*(_L//(k+1))*z for k, z in enumerate(q)))


def _geometry(grid, i, jump, left, right, deg):
    """Equally spaced nodes on one interval with their translated positions."""
    lo, hi = grid[i], grid[i+1]
    out = []
    for m in range(deg+1):
        x = (deg-m)*right + m*left
        y = x + deg*jump
        j = min(len(grid)-2, bisect_right(grid, y//deg)-1)
        if not (i <= j and deg*grid[j] <= y <= deg*grid[j+1]):
            raise ArithmeticError("Translated argument outside the workload domain")
        n, d = deg*hi-x, deg*(hi-lo)
        ny, dy = deg*grid[j+1]-y, deg*(grid[j+1]-grid[j])
        if left == lo and right == hi:
            n, d = m, deg
        out.append((n, d, j, ny, dy))
    return out


def _enclose_cell(primitives, i, h, base, sign, samples, spans, rn, rd):
    # sign=+1 for a subsolution, -1 for a supersolution. rn/rd=lambda/(L*D).
    suffix = sum(primitives[i+1]) if i+1 < len(primitives) else 0

    def known(node):
        n, d, j, ny, dy = node
        val = None if j == i else _poly(primitives[j], ny, dy)
        return n, d, val, ny, dy

    nodes = [known(z) for z in samples]

    def rhs(prim, node):
        n, d, val, ny, dy = node
        if val is None:
            val = _poly(prim, ny, dy)
        return base + ((_poly(prim, n, d)-val)*rn)//rd

    # Candidate only. The residual test below is independent of convergence.
    q = (base, 0, 0, 0, 0)
    for _ in range(10):
        prim = _primitive(q, suffix, h)
        y = [rhs(prim, z) for z in nodes]
        updated = tuple(sum(a*b for a, b in zip(row, y))//_IDEN for row in _INTERP)
        if updated == q:
            break
        q = updated

    # Within each translated span the residual is a polynomial of degree
    # at most 5. Each sampled value differs from the true scaled residual
    # by <= 3 + ceil(rn/rd): floors on q, base, scaled integral, and the
    # difference of two integral floors. The row norms propagate that
    # uncertainty through the exact Bernstein interpolation matrix.
    prim = _primitive(q, suffix, h)
    pad = 3+(rn+rd-1)//rd
    violation = 0
    for span in spans:
        vals = [sign*(_poly(q, z[0], z[1])-rhs(prim, known(z))) for z in span]
        for row, norm in zip(_BERN, _ROW_NORM):
            violation = max(violation, sum(a*b for a, b in zip(row, vals))+norm*pad)
    # Move the constant term only. The integral changes by at most
    # lambda*width times the correction, since future cells are fixed.
    den = _BDEN*(rd-rn*_L*h)
    shift = (violation*rd+den-1)//den
    q = (q[0]-sign*shift, *q[1:])
    primitives[i] = _primitive(q, suffix, h)


def _mesh(pieces, d0, subdivisions):
    D = lcm(subdivisions, d0.denominator,
            *(z.denominator for end, jump, _ in pieces for z in (end, jump)))
    ends = [int(end*D) for end, _, _ in pieces]
    jumps = [int(d*D) for _, d, _ in pieces]
    X = int(D*d0)
    # Extra preimages improve proposals near derivative discontinuities.
    # They are optional. The actual residual test always splits at every
    # translated mesh boundary, even if proposals use a coarser mesh.
    knots = set(ends)
    for _ in range(2):
        old = sorted(knots)
        for l, r, j in zip([0]+ends, ends, jumps):
            if j:
                knots.update(z-j for z in old[bisect_right(old, l+j):bisect_left(old, r+j)])
                if len(knots) > 8*len(ends)+100:
                    break
        if len(knots) > 8*len(ends)+100:
            break
    knots.update(range(0, ends[-1], D//subdivisions))
    knots.add(X)
    return D, sorted(knots), X, ends, jumps


def _pass(law, policy, subdivisions):
    idle, d0, pieces = policy
    rate = law[2]
    D, grid, X, ends, jumps = _mesh(pieces, d0, subdivisions)
    rn, rd = rate.numerator, rate.denominator * _L * D
    n = len(grid)-1
    if rate >= subdivisions:
        raise ArithmeticError("Mesh too coarse for the rate")
    # Four independent one-sided enclosures, in order A-, A+, B-, B+.
    tables = [[None]*n for _ in range(4)]
    for i in range(n-1, -1, -1):
        l, r = grid[i], grid[i+1]
        idx = bisect_left(ends, r)
        jump, h = jumps[idx], r-l
        if not jump:
            for k, table in enumerate(tables):
                tail = sum(table[i+1]) if i+1 < n else 0
                table[i] = (tail, h*_L*_SCALE if k < 2 else 0)
            continue
        _, d, p = pieces[idx]
        charge = rate*d*p*_SCALE
        base = charge.numerator//charge.denominator
        samples = _geometry(grid, i, jump, l, r, _DEG)
        stop = [l] + [z-jump for z in grid[bisect_right(grid, l+jump):bisect_left(grid, r+jump)]] + [r]
        spans = [_geometry(grid, i, jump, a, b, _DEG+1) for a, b in zip(stop, stop[1:])]
        for k, table in enumerate(tables):
            _enclose_cell(table, i, h, _SCALE if k < 2 else base, 1 if k%2 == 0 else -1,
                          samples, spans, rn, rd)

    j = bisect_left(grid, X)
    al, ah, bl, bh = [F(sum(t[0])-sum(t[j]), _L*D*_SCALE) for t in tables]
    al, bl = max(al, d0), max(bl, F(0))
    if al > ah or bl > bh:
        raise ArithmeticError("Inconsistent primitive enclosures")
    busy_lo, busy_hi = al/(1/rate+al), ah/(1/rate+ah)
    prices = [idle]+[p for _, jump, p in pieces if jump]
    low = max((idle*d0+bl)/(1/rate+ah), min(prices)*busy_lo)
    high = min((idle*d0+bh)/(1/rate+al), max(prices)*busy_hi)
    if low > high:
        raise ArithmeticError("Revenue and workload conservation do not intersect")
    return low, high, busy_lo, busy_hi, n


def _outward(x, up):
    y = float(x)
    # Cover both the exact binary float and its decimal JSON representation.
    if up:
        while min(F(y), F(str(y))) < x:
            y = nextafter(y, inf)
    else:
        while max(F(y), F(str(y))) > x:
            y = nextafter(y, -inf)
    return y


def _interval(lo, hi):
    return [_outward(lo, False), _outward(hi, True)]


def _result(lo, hi, busy_lo, busy_hi, method, levels):
    interval = _interval(lo, hi)
    return dict(feasible=True, objective_sense="max", objective_scope=_SCOPE,
                objective_value=float((lo+hi)/2),
                objective_kind="exact" if lo == hi else "certified_interval_midpoint",
                objective_interval=interval, lower_bound=interval[0], upper_bound=interval[1],
                exact_value=str(lo) if lo == hi else None, certified=True,
                busy_fraction_interval=_interval(busy_lo, busy_hi),
                conservation_checked=True, method=method, refinements=levels)




class _UnresolvedPrice(_OtherRule):
    """The current range enclosure does not determine price admissibility."""


def _bernstein_chebyshev(coefficients):
    """Exact Bernstein coefficients for sum c_j T_j(2u-1) on [0,1]."""
    k = len(coefficients)-1
    den = lcm(*(x.denominator for x in coefficients))
    power = [0]*(k+1)
    prev, cur = [0], [1]
    for coef in coefficients:
        z = int(coef*den)
        for i, v in enumerate(cur):
            power[i] += z*v
        nxt = [0]*(len(cur)+1)
        for i, v in enumerate(cur):
            nxt[i] -= 2*v
            nxt[i+1] += 4*v
        for i, v in enumerate(prev):
            nxt[i] -= v
        if len(cur) == 1:
            nxt = [-1, 2]
        prev, cur = cur, nxt
    row = [sum(F(power[i]*comb(j, i), den*comb(k, i)) for i in range(j+1))
           for j in range(k+1)]
    scale = lcm(*(z.denominator for z in row))
    return tuple(int(z*scale) for z in row), scale


def _ranges(row, scale, depth):
    """Bisect by de Casteljau. Each child has denominator scale*2^degree."""
    if not depth:
        yield min(row), max(row), row[0], row[-1], scale
        return
    k = len(row)-1
    left, right = [], []
    for j in range(k, -1, -1):
        left.append(row[0] << j)
        right.append(row[-1] << j)
        row = [a+b for a, b in zip(row, row[1:])]
    yield from _ranges(left, scale << k, depth-1)
    yield from _ranges(right[::-1], scale << k, depth-1)


def _feedback(law, v):
    """Read the coefficient-based rule. A string 'rule' is descriptive only."""
    a, cap, _, c = law
    fields = {"polynomial_intervals", "idle_price", "duration_slack", "cutoff", "reject_price"}
    if not fields.issubset(v) or any(v.get(k) is not None for k in set(v)-fields-{"rule"}):
        raise _OtherRule("Need a complete, unambiguous Chebyshev and square-root rule")
    if "rule" in v and not isinstance(v["rule"], str):
        raise _OtherRule("The optional rule description must be a string")
    idle = _number(v["idle_price"], "idle_price")
    final = _number(v["reject_price"], "reject_price")
    slack = _number(v["duration_slack"], "duration_slack")
    end = _number(v["cutoff"], "cutoff")
    if not (0 <= idle <= a and 0 <= final <= a):
        raise ValueError("Idle and tail prices must lie in [0,a]")
    if not isinstance(v["polynomial_intervals"], list):
        raise ValueError("polynomial_intervals must be a list")
    pieces, left = [], F(0)
    for row in v["polynomial_intervals"]:
        if not isinstance(row, dict) or set(row) != {"upper", "coefficients"}:
            raise _OtherRule("Each Chebyshev interval requires upper and coefficients")
        right = _number(row["upper"], "upper")
        co = row["coefficients"]
        if right <= left or not isinstance(co, list) or not co:
            raise ValueError("Expected increasing endpoints and nonempty coefficient arrays")
        if len(co) > 129:
            raise _OtherRule("Chebyshev degree exceeds the supported verification range")
        pieces.append((left, right, _bernstein_chebyshev([_number(x, "coefficient") for x in co])))
        left = right
    if not 0 <= left <= end:
        raise ValueError("cutoff must be at least the last polynomial endpoint")
    # On the square-root piece the requested a-p increases continuously.
    if left < end and ((slack < 0 and slack*slack > 2*c*left)
                       or slack > a or (a-slack)**2 < 2*c*end):
        raise ValueError("The square-root branch quotes a price outside [0,a]")
    # Even if the final quote admits customers, apply the actual choice rule.
    d = min(cap, a-final)
    stop = ((a-final)*d-d*d/2)/c
    if end > (a*cap-cap*cap/2)/c+cap:
        raise _OtherRule("cutoff exceeds the supported workload range")
    return idle, pieces, left, end, slack, final, stop


def _dyadic(width, freq):
    return max(0, ((width.numerator*freq-1)//width.denominator).bit_length())


def _control_cells(law, spec, freq):
    """Each cell bounds actual duration and payment, including possible balking."""
    a, cap, rate, c = law
    idle, polys, last, end, slack, final, stop = spec
    H = (a*cap-cap*cap/2)/c+cap
    d0 = min(cap, a-idle)
    segments = [(l, r, row, _dyadic(r-l, freq)) for l, r, row in polys]
    if end > last:
        segments.append((last, end, None, _dyadic(end-last, freq)))
    if stop > end:
        segments.append((end, stop, "tail", _dyadic(stop-end, freq)))
    D = lcm(10**20, *(z.denominator for z in (a, cap, slack, H, d0, final)),
            *(v.denominator for l, r, _, k in segments for v in (l, (r-l)/(1 << k))))
    A, C, E, X = (int(z*D) for z in (a, cap, slack, H))
    cn, cd = 2*c.numerator*D, c.denominator
    grid, cells = [0], []

    def add(r, lo, hi, accepted=None):
        # lo and hi enclose the requested a-p. At a constant price the
        # customer's service is z=min(C,a-p) iff 2(a-p)z-z^2 >= 2*c*w.
        l = grid[-1]
        zl, zh = min(lo, C), min(hi, C)
        if accepted is None:
            if (2*hi-zh)*zh*cd < cn*l:
                accepted = False
            elif (2*lo-zl)*zl*cd >= cn*r:
                accepted = True
        if accepted is False:
            zl = zh = 0
        elif accepted is None:
            zl = 0
        cells.append((zl, zh, (A-hi)*zl, (A-lo)*zh))
        grid.append(r)

    for l, r, row, depth in segments:
        h = int((r-l)*D)//(1 << depth)
        if row == "tail":
            d = int((a-final)*D)
            for _ in range(1 << depth):
                add(grid[-1]+h, d, d, True)
        elif row is None:
            for _ in range(1 << depth):
                x = grid[-1]
                low = isqrt(cn*x//cd)
                high = isqrt(cn*(x+h)//cd)+1
                # With u=sqrt(2*c*w), requested duration u+epsilon, a
                # negative epsilon always balks. For epsilon >= 0 entry
                # is automatic below the cap. Above it the exact criterion
                # is (max(u-C,0))^2 <= 2*C*epsilon.
                admit = None
                if E < 0 or max(0, low-C)**2 > 2*C*E:
                    admit = False
                elif max(0, high-C)**2 <= 2*C*E:
                    admit = True
                add(x+h, max(0, low+E), min(A, high+E), admit)
        else:
            for mn, mx, start, finish, den in _ranges(*row, depth):
                if min(start, finish) < 0 or max(start, finish)*D > A*den:
                    raise ValueError("Chebyshev price outside [0,a]")
                if mn < 0 or mx*D > A*den:
                    raise _UnresolvedPrice("Chebyshev price bounds need further refinement")
                add(grid[-1]+h, mn*D//den, (mx*D+den-1)//den)
    if grid[-1] < X:
        grid.append(X)
        cells.append((0, 0, 0, 0))
    return grid, cells, D, int(d0*D)


def _constant_spec(policy):
    idle, d0, pieces = policy
    factor = lcm(d0.denominator, *(z.denominator for row in pieces for z in row))
    rows = [(int(end*factor), int(d*factor), int(p*factor)) for end, d, p in pieces]
    return idle, int(d0*factor), factor, rows


def _constant_cells(spec, freq):
    _, d0, factor, rows = spec
    # Exact payments after the admission test, with outward test intervals
    # needed only for the workload integrals. Use finer cells on long runs.
    grid, cells = [0], []
    shift = max(0, ((rows[-1][0]*freq-1)//factor).bit_length())
    D = factor << shift
    for end, jump, price in rows:
        width = (end << shift)-grid[-1]
        count = 1 << max(0, ((width*freq-1)//D).bit_length()) if jump else 1
        h = width // count
        d = jump << shift
        pay = d*(price << shift)
        cells.extend([(d, d, pay, pay)]*count)
        grid.extend(range(grid[-1]+h, (end << shift)+1, h))
    return grid, cells, D, d0 << shift


def _cell_pass(law, spec, freq, constant=False):
    """Bound A and B with nonnegative piecewise constants on a common mesh.

    For l<x<=r and zl<=d(x)<=zh, the interval [x,x+d(x)] contains
    [r,l+zl] if nonempty and lies in [l,r+zh]. Thus the lower test uses
    only future cells. The upper test charges the entire present cell
    and divides by 1-lambda*(r-l). All integrals and outward rounding
    use integer arithmetic. The inactive tail has A=1 and B=0 exactly.
    """
    if constant:
        grid, cells, D, X = _constant_cells(spec, freq)
    else:
        grid, cells, D, X = _control_cells(law, spec, freq)
    n = len(cells)
    rn, rd = law[2].numerator, law[2].denominator
    den = rd*D*D
    # Suffix integrals at grid points in units of 1/(D*SCALE).
    al, ah, bl, bh = ([0]*(n+1) for _ in range(4))

    def back(t, j, x):
        # The suffix is affine within each cell, with exact integer slope.
        if j == n:
            return 0
        return t[j]-(x-grid[j])*((t[j]-t[j+1])//(grid[j+1]-grid[j]))

    for i in range(n-1, -1, -1):
        l, r = grid[i], grid[i+1]
        h = r-l
        zl, zh, pl, ph = cells[i]
        if not zh:
            al[i], ah[i] = al[i+1]+h*_SCALE, ah[i+1]+h*_SCALE
            bl[i], bh[i] = bl[i+1], bh[i+1]
            continue
        y = min(grid[-1], max(r, l+zl))
        z = min(grid[-1], r+zh)
        j, k = bisect_right(grid, y)-1, bisect_right(grid, z)-1
        upper = den-rn*h*D
        if upper <= 0:
            raise ArithmeticError("Feedback mesh too coarse for arrival rate")
        for t, src in ((al, den*_SCALE), (bl, rn*pl*_SCALE)):
            num = src+rn*D*(t[i+1]-back(t, j, y))
            t[i] = t[i+1]+h*(num//den)
        for t, src in ((ah, den*_SCALE), (bh, rn*ph*_SCALE)):
            num = src+rn*D*(t[i+1]-back(t, k, z))
            t[i] = t[i+1]+h*((num+upper-1)//upper)

    j = bisect_right(grid, X)-1
    la, ua, lb, ub = [F(t[0]-back(t, j, X), D*_SCALE) for t in (al, ah, bl, bh)]
    idle, rate, d0 = spec[0], law[2], F(X, D)
    if not (d0 <= la <= ua and 0 <= lb <= ub):
        raise ArithmeticError("Inconsistent bounds on duration or payment")
    bmin, bmax = la/(1/rate+la), ua/(1/rate+ua)
    lo = (idle*d0+lb)/(1/rate+ua)
    hi = min((idle*d0+ub)/(1/rate+la), law[0]*bmax)
    if lo > hi:
        raise ArithmeticError("Payment bound contradicts workload conservation")
    return lo, hi, bmin, bmax, n


def _positive_test(law, spec, constant=False):
    levels = []
    lo, hi, bmin, bmax = F(0), law[0], F(0), F(1)
    for power in range(8, 17):
        if levels and levels[-1]["cells"] >= 150000:
            break
        freq = max(1 << power, 2*int(law[2])+2)
        try:
            l, u, bl, bh, n = _cell_pass(law, spec, freq, constant)
        except _UnresolvedPrice:
            if power == 16:
                raise
            continue
        levels.append(dict(subdivisions_per_minute=freq, cells=n,
                           objective_interval=_interval(l, u),
                           busy_fraction_interval=_interval(bl, bh)))
        lo, hi, bmin, bmax = max(lo, l), min(hi, u), max(bmin, bl), min(bmax, bh)
        if lo > hi or bmin > bmax:
            raise ArithmeticError("Nonoverlapping feedback certificates")
        if len(levels) >= 2 and hi-lo <= max(F(1, 10**8), lo/400):
            break
    return _result(lo, hi, bmin, bmax,
                   "fixed-policy generator inequalities with rational interval enclosures", levels)


def evaluate(data, variables, proof=None):
    """Score a submitted rule. No supplied objective, bound or benchmark is used.

    The optional proof argument is ignored. Every interval is reconstructed
    solely from the submitted variables and the instance. 'certified' applies
    to the interval for this policy. It does not certify global optimality.
    Invalid input instances raise an exception instead of penalizing a policy.
    """
    law = _law(data)
    try:
        if isinstance(variables, dict) and "polynomial_intervals" in variables:
            return _positive_test(law, _feedback(law, variables))
        policy = _policy(law, variables)
    except (_OtherRule, ValueError) as exc:
        return dict(feasible=None if isinstance(exc, _OtherRule) else False,
                    certified=False, objective_value=None, objective_interval=None,
                    objective_scope=_SCOPE, objective_sense="max", reason=str(exc))
    idle, d0, pieces = policy
    if d0 == 0 or not any(d for _, d, _ in pieces):
        busy = d0/(1/law[2]+d0)
        return _result(idle*busy, idle*busy, busy, busy, "exact idle-cycle ratio", [])
    if len(pieces) >= 1024:
        return _positive_test(law, _constant_spec(policy), True)
    levels = []
    lo, hi, busy_lo, busy_hi = F(0), law[0], F(0), F(1)
    first = max(4, 2*int(law[2])+2)
    for level in range(5):
        subdivisions = first * 2**level
        low, high, b_low, b_high, n = _pass(law, policy, subdivisions)
        levels.append(dict(subdivisions_per_minute=subdivisions, cells=n,
                           objective_interval=_interval(low, high),
                           busy_fraction_interval=_interval(b_low, b_high)))
        lo, hi = max(low, lo), min(high, hi)
        busy_lo, busy_hi = max(b_low, busy_lo), min(b_high, busy_hi)
        if lo > hi or busy_lo > busy_hi:
            raise ArithmeticError("Nonoverlapping certificates on different grids")
        if level >= 1 and hi-lo <= F(1, 10**9):
            break
    return _result(lo, hi, busy_lo, busy_hi,
                   "fixed-policy generator inequalities, rational Bernstein bounds", levels)
