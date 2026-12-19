"""Enclose the original control-band objective using exact rational arithmetic.

At zero drift the cost is rational. For nonzero drift the only nonrational
terms in (39) are exponentials. The exponential Taylor series is first bounded
on [0,1/2] by its positive tail and then squared with outward dyadic rounding.
"""
from dataclasses import dataclass
from fractions import Fraction as F


def rational(x):
    return x if isinstance(x, F) else F(str(x))


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("Empty interval")

    def __add__(self, other):
        other = box(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) - self

    def __mul__(self, other):
        other = box(other)
        z = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(z), max(z))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("Denominator enclosure contains zero")
        return self * Interval(1/other.hi, 1/other.lo)


def box(x):
    if isinstance(x, Interval):
        return x
    x = rational(x)
    return Interval(x, x)


def outward(value, scale):
    return Interval(F((value.lo*scale).__floor__(), scale), F((value.hi*scale).__ceil__(), scale))


def exp_nonpositive(arg, bits):
    if arg > 0:
        raise ValueError("Expected a nonpositive scaled exponent")
    if not arg:
        return box(1)
    y, squares = -arg, 0
    while y > F(1,2):
        y /= 2
        squares += 1
    scale = 1 << bits
    total = term = F(1)
    order = 0
    while True:
        first_omitted = term*y/(order+1)
        # The first subsequent ratio is y/(order+2) and all later ratios shrink.
        tail = first_omitted / (1-y/(order+2))
        if tail*scale <= 1:
            break
        term = first_omitted
        order += 1
        total += term
    value = outward(Interval(1/(total+tail), 1/total), scale)
    for _ in range(squares):
        value = outward(value*value, scale)
    return value


def objective(mu, variance, h, K, k, L, ell, q, Q, S, *, capacity, up, down, tolerance="1e-14"):
    mu, variance, h, K, k, L, ell, q, Q, S, cap, u, d, tol = map(
        rational, (mu, variance, h, K, k, L, ell, q, Q, S, capacity, up, down, tolerance))
    s = S-Q
    if not (variance > 0 and h > 0 and K > 0 and L > 0 and k >= 0 and ell >= 0 and tol > 0
            and 0 < q <= Q < S <= cap and q <= u and s <= d):
        raise ValueError("Policy or fixed data violate the selected joint model")
    if mu == 0:
        H = 2*S-s-q
        value = h*(3*S*S-3*S*s+s*s-q*q)/(3*H) + variance*(K/q+k+L/s+ell)/H
        return box(value), 0
    beta = 2*mu/variance
    bits = 96
    while bits <= 8192:
        if beta > 0:
            C = exp_nonpositive(-beta*q,bits) - 1
            D = exp_nonpositive(-beta*Q,bits) * (exp_nonpositive(-beta*s,bits) - 1)
        else:
            # Divide C,D by e^(-beta*S), a positive common factor. All
            # remaining exponential arguments are nonpositive for any drift.
            C = exp_nonpositive(beta*(S-q),bits) - exp_nonpositive(beta*S,bits)
            D = 1 - exp_nonpositive(beta*s,bits)
        denom = s*C-q*D
        if not (denom.lo <= 0 <= denom.hi):
            mean = ((S*S-Q*Q)*C-q*q*D)/(2*denom)-variance/(2*mu)
            cost = h*mean + (mu*((L+ell*s)*C+(K+k*q)*D))/denom
            if cost.hi-cost.lo <= tol:
                return cost, bits
        bits *= 2
    raise ArithmeticError("The requested objective precision was not certified")


def feasible_band(capacity, up, down):
    cap, u, d = map(rational, (capacity, up, down))
    if min(cap,u,d) <= 0:
        raise ValueError("The selected model requires positive bounds")
    q, s = min(u,cap/4), min(d,cap/4)
    return q, cap-s, cap
