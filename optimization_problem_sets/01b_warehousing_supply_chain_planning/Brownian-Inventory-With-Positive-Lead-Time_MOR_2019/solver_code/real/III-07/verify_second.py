"""Verify a discounted verification inequality directly on each fine mesh cell.

The Gaussian CDF is never evaluated.  A polynomial minorant of exp(-z) is
integrated twice and an upper curvature bound extends both endpoint checks
to the whole cell. Only Python standard-library integer/rational arithmetic
is used. This program prints deterministic JSON; the external runner times it.
"""
from datetime import date
from fractions import Fraction as F
from hashlib import sha256
import json
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGITS = 24


def source_file(name, digest):
    for path in (HERE / name, HERE.parent / name):
        if path.is_file():
            raw = path.read_bytes()
            assert sha256(raw).hexdigest() == digest, f"unexpected bytes in {path}"
            return raw
    raise FileNotFoundError(name)


def decimal_outer(q, places, upper=False):
    scale = 10**places
    val = -((-q.numerator * scale) // q.denominator) if upper else q.numerator * scale // q.denominator
    sign = "-" if val < 0 else ""
    whole, remainder = divmod(abs(val), scale)
    return f"{sign}{whole}.{remainder:0{places}d}"


def sqrt_box(q):
    mult = 10**DIGITS
    n = isqrt((q.numerator * mult**2) // q.denominator)
    lo, hi = F(n, mult), F(n + 1, mult)
    assert 0 <= lo**2 <= q < hi**2
    return lo, hi


def atan_box(x, count):
    # Even number of terms ends in a negative term for positive x < 1.
    assert 0 < x < 1 and count % 2 == 0
    total = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(count))
    return total, total + x**(2*count+1)/(2*count+1)


def pi_box():
    # Addition of atan(1/2) and atan(1/3) gives pi/4.
    a, A = atan_box(F(1, 2), 46)
    b, B = atan_box(F(1, 3), 32)
    return 4*(a+b), 4*(A+B)


def verify():
    wh = "cf0bb6d32eebc70ed22b5cedc2bdce82d1c727f183fb5320375c6f7cea3550a4"
    ch = "a9403088aee721690249a09c4629c8cae19188c45f2855ade76c6e288a82052b"
    mh = "695576322459bb0d0c62f112448f258692c5fe2f0ed9d1690a41ddb66d681db1"
    cert = json.loads(source_file("witness.json", wh))
    case = json.loads(source_file("case.json", ch))
    source_file("model.tex", mh)
    obs = {date.fromisoformat(d): F(x) for d, x in case["selected_days"]}
    assert len(obs) == len(case["selected_days"]) == 46
    a = sum(obs.values())/len(obs)
    v = sum((x-a)**2 for x in obs.values())/len(obs)
    gamma = F(case["discount_per_day"])
    assert (a, v, gamma) == (F(153,460), F(8837,211600), F(1,7300))
    assert case["lead_days"] == case["up_cost"] == case["down_cost"] == case["holding"] == 1
    assert case["backlog"] == 3 and case["initial_profile"] == "X0(u)=a min(u,1)"

    g, den = cert["grid_denominator"], cert["derivative_denominator"]
    numerator = cert["derivative_numerators"]
    lam = F(cert["level"])
    assert (g, den, len(numerator), lam) == (2048, 10**12, 1537, F(33747,125000))
    assert numerator[0] == 0 and all(type(k) is int and 0 <= k <= den for k in numerator)
    assert all(l <= r for l, r in zip(numerator, numerator[1:]))

    pi_lo, pi_hi = pi_box()
    # C = 4 sigma/sqrt(2*pi). L''(x)=(C/v)*exp(-x^2/(2v)).
    C_lo = 4*sqrt_box(v/(2*pi_hi))[0]
    C_hi = 4*sqrt_box(v/(2*pi_lo))[1]
    # Taylor remainder at -gamma has alternating sign, also after integrating.
    exp_terms = [(-gamma)**j/factorial(j) for j in range(11)]
    e_lo, e_hi = sum(exp_terms[:10]), sum(exp_terms)
    assert 0 < e_lo < e_hi < 1
    k_lo, k_hi = gamma/e_hi, gamma/e_lo
    # c*exp(gamma)>1 follows from 1-exp(-gamma)<gamma and exp(gamma)>1.
    assert e_lo > 1-gamma and k_hi < 1

    # Taylor at 0 through odd degree is a global lower bound for exp(-z), z>=0.
    # L=C+(kappa-1)x+(C/v)*int_0^x (x-u) exp(-u^2/(2v))du.
    # With y=x^2/(2v), the integrated summands are C*2*y*(-y)^j/[j!(2j+1)(2j+2)].
    deg = 37
    co = [F((-1)**j, factorial(j)*(2*j+1)*(2*j+2)) for j in range(deg+1)]
    def lower_loss(x):
        assert x >= 0
        y = x*x/(2*v)
        polynomial = co[-1]
        for c in reversed(co[:-1]):
            polynomial = polynomial*y+c
        factor = 1+2*y*polynomial
        assert factor > 0
        return C_lo*factor+(k_lo-1)*x

    L = [lower_loss(F(i,g)) for i in range(len(numerator))]
    maxcurv = C_hi/v
    chord = maxcurv/(8*g*g)
    f = F(0)
    min_margin = None
    worst_cell = None
    for i, (li, ri) in enumerate(zip(numerator, numerator[1:])):
        left, right = F(li,den), F(ri,den)
        slope = (right-left)*g
        next_f = f+(left+right)/(2*g)
        # On each *closed* cell use this cell's own slope at both endpoints.
        residual_left = L[i] + v*slope/2 - a*left - gamma*f - lam
        residual_right = L[i+1] + v*slope/2 - a*right - gamma*next_f - lam
        # R''=L''-gamma*slope <= C/v, so the chord can exceed R by <= M*h^2/8.
        margin = min(residual_left,residual_right)-chord
        assert margin >= 0, f"cell {i}: {decimal_outer(margin,12)}"
        if min_margin is None or margin < min_margin:
            min_margin, worst_cell = margin, i
        f = next_f

    # Left p=f=0. L is convex and L'(0)=kappa-1<0.
    left_margin = L[0]-lam
    assert left_margin >= 0
    # Right p is constant. Cantelli gives P(sigma*Z >= x) <= v/(v+x*x).
    # Hence R'(x)=L'(x)-gamma*p >= 1+kappa-4*v/(v+x*x)-gamma*p.
    endpoint = F(len(numerator)-1,g)
    last = F(numerator[-1],den)
    right_drift = 1+k_lo-4*v/(v+endpoint**2)-gamma*last
    right_margin = L[-1]-a*last-gamma*f-lam
    assert right_drift > 0 and right_margin >= 0

    # D0=C*int_0^1 sqrt(t)*exp(-gamma*t)dt, with rigorous termwise integral bounds.
    terms0 = [q*F(2,2*j+3) for j,q in enumerate(exp_terms)]
    Dlo, Dhi = C_lo*sum(terms0[:10]), C_hi*sum(terms0)
    lower, upper = a/gamma+Dlo+e_lo*lam/gamma, a/gamma+Dhi+e_hi*lam/gamma
    assert 0 < Dlo <= Dhi and lower <= upper
    return {
        "verified":True,"independent_method":"integrated degree-37 exponential minorant, fine-cell chord curvature remainder, Cantelli right-tail slope",
        "case_sha256":ch,"model_sha256":mh,"witness_sha256":wh,"level":str(lam),
        "fine_cells_checked":len(numerator)-1,"node_count":len(numerator),"maximum_x":str(endpoint),
        "capped_control_slope_range":[str(F(min(numerator),den)),str(F(max(numerator),den))],
        "minimum_cell_slack_lower":decimal_outer(min_margin,12),"minimum_cell_slack_attaining_index":worst_cell,
        "maximum_chord_deduction_upper":decimal_outer(chord,12,True),
        "left_tail_slack_lower":decimal_outer(left_margin,12),"right_tail_slack_lower":decimal_outer(right_margin,12),
        "right_tail_residual_derivative_lower":decimal_outer(right_drift,12),
        "first_day_cost_interval":[decimal_outer(Dlo,12),decimal_outer(Dhi,12,True)],
        "all_policy_cost_lower_bound":decimal_outer(lower,6),
        "lower_bound_formula_interval":[decimal_outer(lower,12),decimal_outer(upper,12,True)],
        "objective":"infinite-horizon discounted inventory cost; upper endpoint encloses the certificate formula only",
        "shocks":"drift -a, variance rate sigma^2, independent one-day future increment",
        "arithmetic":"exact rational sums, integer square roots and alternating arctan enclosure of pi"
    }


if __name__=="__main__":
    print(json.dumps(verify(),indent=2,sort_keys=True))
