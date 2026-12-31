r"""Exact solutions under equation (9) of Liu, Wang, Wang and Zhuang.

## Small

Set $b=1/\sqrt{2}$ and $a=1-b$. The function

$$
g(t)=(2\sqrt{2}-2)t+2(t-b)_+^2
$$

is below $h$ and agrees at zero and throughout $[b,1]$. On the left half the difference is $2t(2-\sqrt{2}-t)$, and between $1/2$ and $b$ it is $2(t-b)^2$. For any feasible sum $Z=X+Y$ with survival function $S$,

$$
\int_0^2(S(z)-u)_+\,dz=\max_{0\le z\le2}\{\mathbb E[\min(Z,z)]-uz\}.
$$

The identity follows from monotonicity of $S$. Pointwise,
$\min(X+Y,z)\ge\min(X,z/2)+\min(Y,z/2)$, with equality for $X=Y$. Thus every such hinge integral is minimized by the identical coupling. The linear part of $g$ has fixed integral since the mean sum is one. The quadratic part is four times the integral of these hinges from $b$ to one. This gives a common lower bound for every coupling.

Use $X=U$ and take $Y=U$ below $a$ and $Y=1+a-U$ above it. Reflection preserves Lebesgue measure on the upper interval. The survival function of the resulting sum is $1-z/2$ up to $2a$, then $b$ up to $1+a$ and zero thereafter, ignoring boundary points. It attains the hinge minima for every $u\ge b$ and has $h(S)=g(S)$. Direct integration yields $2\int_b^1h(t)\,dt+b h(b)=(4-\sqrt{2})/3$. The proof extends the paper's comparison of two particular couplings.

## Medium

Here $h(t)=t^2$ is convex and the sum cost is increasing and submodular. Theorem 1 gives a comonotone minimum. Independently, this distorted expectation equals the expectation of the minimum of two independent copies of a cost. The minimum of two sums is at least the sum of the two coordinate minima, whose expectations are fixed by the marginals. Common ranks make the inequality an equality. Under this plan,

$$
\int_0^1 2(1-u)(1+3u+u^2+u^3)\,du=34/15 .
$$

## Large

The weights of the three complement powers sum to one, so $h$ is a convex combination of increasing concave distortions $1-(1-t)^m$. The cost $x_+ y_+$ is coordinatewise increasing and supermodular on the entire plane. Its rectangle difference is the product of the nonnegative increments of the two positive parts. Theorem 1 therefore gives a countermonotone minimum over all couplings.

Take $X=Q_X(U)$ and $Y=Q_Y(1-U)$. Both ranks are uniform. The factors $(2+U)^3$ cancel. The cost as a function of $U$ first rises and then falls. To integrate in cost order use $R=|2U-1|$, also uniform. Then $Z=(9-R^2)^4/256$ is decreasing in $R$. With $(m,w_m)$ equal to $(2,1),(5,2),(9,1)$, the exact minimum is

$$
\int_0^1\frac{(9-r^2)^4}{256}h'(r)\,dr
=\sum_m\frac{w_m}{1024}\sum_{j=0}^4
\frac{(-1)^j{4\choose j}9^{4-j}}{{m+2j\choose 2j}}
=\frac{4333657551}{174254080}.
$$

The reference solver uses beta integrals. The validator expands both factors into monomials and integrates the product with exact fractions. The test suite also integrates the original quantile expressions numerically.
"""

from fractions import Fraction as Q
from math import comb, sqrt
from common import TIERS, blob, source


def parameters(d, i):
    # The closed forms below have hypotheses on c, the marginal laws and h.
    # Reject other data even if a tier label or model identifier matches.
    expected, _ = source(532).generate(0, TIERS[i])
    if blob(d) != blob(expected):
        raise ValueError("unrecognized transport data")
    assert d["domain"] == "all Borel couplings"
    x, y = d["marginals"]
    h = d["distortion"]
    if i == 0:
        assert d["cost"] == "x+y" and x == y == ["uniform", 0, 1]
        assert h == dict(cut="1/2", polynomial_ascending=[[0, 2, -2], [1, -2, 2]])
    elif i == 1:
        assert d["cost"] == "x+y" and h == {"power": 2}
        assert [x["quantile_ascending"], y["quantile_ascending"]] == [[1, 1, 1], [0, 2, 0, 1]]
    elif i == 2:
        assert d["cost"] == "max(x,0)*max(y,0)"
        assert x["quantile_factors"] == [[1, 1, 4], [2, 1, 3]]
        assert y["quantile_factors"] == [[1, 1, 4], [3, -1, -3]]
        assert h == {"complement_powers": [[2, 1], [5, 2], [9, 1]]}
    else:
        raise ValueError("unknown tier")
    return x, y, h


def solve(d, i):
    x, y, h = parameters(d, i)
    if i == 0:
        return dict(
            kind="exact_uniform_transport",
            score=(4 - sqrt(2)) / 3,
            exact="(4-sqrt(2))/3",
            policy=dict(X="uniform[0,1]", a="1-1/sqrt(2)", Y="X if X<=a else 1+a-X"),
            lower_witness="g(u)=(2*sqrt(2)-2)*u+2*max(u-1/sqrt(2),0)^2",
        )
    if i == 1:
        # Theorem 1. Under C+, integrate the two quantiles against 2(1-u).
        value = sum(
            Q(2 * c, (j + 1) * (j + 2))
            for marginal in (x, y)
            for j, c in enumerate(marginal["quantile_ascending"])
        )
        coupling = "U"
        witness = "Theorem 1: convex h, increasing submodular cost"
    else:
        # Under C-, R=|2U-1| is uniform. The cost (9-R^2)^4/256
        # decreases in R. Integrate this polynomial against h'(R).
        powers = h["complement_powers"]
        total = sum(w for m, w in powers)
        # Integral of r^(2j) m(1-r)^(m-1) is 1/binom(m+2j,2j).
        value = sum(
            Q(w * comb(4, j) * 9 ** (4 - j) * (-1) ** j, total * 256 * comb(m + 2 * j, 2 * j))
            for m, w in powers
            for j in range(5)
        )
        coupling = "1-U"
        witness = "Theorem 1: concave h, increasing supermodular cost"
    return dict(
        kind="exact_distorted_transport",
        score=float(value),
        exact=str(value),
        policy=dict(U="uniform[0,1]", X="Q_X(U)", Y=f"Q_Y({coupling})"),
        lower_witness=witness,
    )


def validate(d, i, answer):
    """Check the reference plan and rational value, using a second integration."""
    _, _, h = parameters(d, i)
    if i == 0:
        # At b=1/sqrt(2), integral = 2 int_b^1 h(t) dt + b h(b).
        b = 1 / sqrt(2)
        assert (
            abs(
                answer["score"]
                - (4 / 3 - 2 * (b - b * b + 2 * b**3 / 3) + b * (1 - 2 * b + 2 * b * b))
            )
            < 1.0e-14
        )
    elif i == 1:
        # Integrate 2(1-u)*(1+3u+u^2+u^3).
        value = sum(Q(c, j + 1) for j, c in enumerate([2, 4, -4, 0, -2]))
        assert answer["exact"] == str(value)
    else:
        # Expand h' in powers of r, separately multiply (9-r*r)^4.
        coeff = [1]
        for _ in range(4):
            coeff = [9 * a - b for a, b in zip(coeff + [0], [0] + coeff)]
        powers = h["complement_powers"]
        value = sum(
            Q(w * m * comb(m - 1, k) * (-1) ** k * c, 4 * 256 * (2 * j + k + 1))
            for m, w in powers
            for k in range(m)
            for j, c in enumerate(coeff)
        )
        assert answer["exact"] == str(value)
    reference = solve(d, i)
    assert all(blob(answer[k]) == blob(v) for k, v in reference.items())
