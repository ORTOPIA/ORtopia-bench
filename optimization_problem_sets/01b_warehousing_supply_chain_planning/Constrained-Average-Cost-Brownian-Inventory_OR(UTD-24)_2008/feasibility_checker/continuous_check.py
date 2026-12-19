"""Replay bounded Brownian control certificates by a second implementation.

Uses the paper's eqs. (5)-(12), (78)-(80), and the fixed-band boundary-value
problem (36)-(38). Uses no producer modules or optimization routines. Rechecks the submitted
root box and exact policy from each solution against the primary inputs.
"""
import argparse
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter

import mpmath
from mpmath import iv, mp
import sympy as sy



KEYS = ("mu", "sigma_squared", "h", "K", "k", "L", "ell", "M", "u", "d")
PARAM = sy.symbols("mu v h K k L ell M u d", real=True)
AXES = sy.symbols("z1:4", real=True)


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"), parse_float=Decimal)


def interval(value):
    exact = Fraction(str(value))
    return iv.mpf(exact.numerator) / exact.denominator


def evaluate(expr, variables):
    """Walk the symbolic polynomial/exponential expression with outward rounding."""
    @lru_cache(None)
    def visit(node):
        if node in variables:
            return variables[node]
        if node.is_Rational:
            return interval(node)
        if node.is_Add:
            return sum(map(visit, node.args), interval(0))
        if node.is_Mul:
            return math.prod(map(visit, node.args), start=interval(1))
        if node.is_Pow and node.exp.is_Integer:
            return visit(node.base) ** int(node.exp)
        if node.func == sy.exp:
            return iv.exp(visit(node.args[0]))
        raise ValueError(f"Unrecognized symbolic operator: {node}")
    return visit(sy.sympify(expr))


@lru_cache(None)
def equations(active, zero, equal_resets=False):
    """Use one free coordinate for each active cap or its inactive primal slack."""
    mu, v, h, K, k, L, ell, M, u, d = PARAM
    z1, z2, z3 = AXES
    up, down, capacity = active
    q, eta = (u, z1) if up else (z1, 0)
    s, tau = (d, z2) if down else (z2, 0)
    gap, lam = (M - q - s, z3) if capacity else (z3, 0)
    Q = q + gap
    S = Q + s
    c = k + eta + ell + tau
    if zero:
        # Equations (10)-(12) for the Lagrange-adjusted intervention costs.
        rhs = [
            h*s**3/(6*v) + lam*s/2,
            h*gap*(gap+s)/v + lam*gap/s,
            h*(Q**3-gap**3)/(3*v) + (h*s/v+lam/s)*(Q**2-gap**2)/2 + (gap-Q)*c,
        ]
        cost = (h*(3*S*S-3*S*s+s*s-q*q)/3 + v*(K/q+k+L/s+ell))/(2*S-s-q)
    else:
        b = 2*mu/v
        exp = sy.exp
        rhs = [
            -h*(s*s*(1+exp(b*s))/(2*mu*(1-exp(b*s))) + s/(b*mu))
            + lam*(s/(1-exp(-b*s)) - 1/b),
            -h*gap/mu - h*s*(1-exp(b*gap))/(mu*(1-exp(-b*s)))
            + lam*(exp(b*gap)-1)/(1-exp(-b*s)),
            h*q*s*exp(b*s)/(mu*(1-exp(b*s))) + h*(gap*gap-Q*Q)/(2*mu)
            + h*s*(exp(b*Q)-exp(b*gap))/(mu*b*(1-exp(-b*s))) - c*q
            + lam*((exp(b*Q)-exp(b*gap))/(b*(1-exp(-b*s)))-q/(1-exp(-b*s))),
        ]
        C = exp(-b*q)-1
        D = exp(-b*S)-exp(-b*Q)
        denom = s*C-q*D
        cost = h*((S*S-Q*Q)*C-q*q*D)/(2*denom) - h/b + mu*((L+ell*s)*C+(K+k*q)*D)/denom

    residuals = sy.Matrix([rhs[0]-(L-tau*d), rhs[1]-c, rhs[2]-(K-eta*u)])
    if equal_resets:
        # Delta=0, with zero adjusted unit costs, makes the original second row
        # identically zero, and is part of this certificate's defining system.
        residuals[1] = gap
    coordinates = (q, s, gap, S, eta, tau, lam)
    return residuals, residuals.jacobian(AXES), cost, coordinates


def krawczyk(records, inputs, equations_, jacobian):
    bounds = [tuple(map(Fraction, pair)) for pair in records]
    # A directly imposed zero coordinate can collapse the producer's box
    # to a point. Verify an independent neighborhood around that coordinate.
    padding = Fraction(1,10**45)
    bounds = [(lo-padding,hi+padding) if lo==hi else (lo,hi) for lo,hi in bounds]
    center = [interval((lo+hi)/2) for lo, hi in bounds]
    boxes = [iv.mpf([interval(lo).a, interval(hi).b]) for lo, hi in bounds]
    middle_at = inputs | dict(zip(AXES, center))
    boxes_at = inputs | dict(zip(AXES, boxes))
    residual = [evaluate(e, middle_at) for e in equations_]
    derivative = [[evaluate(jacobian[i, j], boxes_at) for j in range(3)] for i in range(3)]

    # The numerical inverse is only a proposal. Certify its rationalized matrix
    # is nonsingular exactly, then use that same matrix in the interval test.
    approx_jac = mp.matrix([[mp.mpf(evaluate(jacobian[i, j], middle_at).mid)
                             for j in range(3)] for i in range(3)])
    approx = approx_jac**-1
    rational_preconditioner = sy.Matrix(3, 3, lambda i, j: sy.Rational(mp.nstr(approx[i, j], 50)))
    require(rational_preconditioner.det() != 0, "Singular preconditioner")
    pre = [[interval(rational_preconditioner[i, j]) for j in range(3)] for i in range(3)]
    image = []
    for i in range(3):
        value = center[i] - sum(pre[i][j]*residual[j] for j in range(3))
        for j in range(3):
            factor = int(i == j) - sum(pre[i][k]*derivative[k][j] for k in range(3))
            value += factor*(boxes[j]-center[j])
        image.append(value)
    require(all(b.a < h.a <= h.b < b.b for b, h in zip(boxes, image)),
            "The interval fixed-point image is not strictly inside the reported root box")
    return inputs | dict(zip(AXES, image))


def cost_from_ode(primary, band):
    """Solve (36)-(38) by eliminating coefficients of V, without formula (39)."""
    mu, v, h, K, k, L, ell, _, _, _ = [Fraction(primary[name]) for name in KEYS]
    q, Q, S = band
    s = S-Q
    if not mu:
        # V(t)=A*t+B*t^2+h*t^3/(3*v), V(0)=0. g=-v*B.
        cubic = h/(3*v)
        y1 = K+k*q-cubic*q**3
        y2 = L+ell*s-cubic*(Q**3-S**3)
        B = (q*y2+s*y1)/(q*(Q**2-S**2)+s*q**2)
        exact = -v*B
        return interval(exact), exact
    # V(t)=A*(exp(-b*t)-1)+B*t+h*t^2/(2*mu), normalized at zero.
    # Then g=-mu*B-v*h/(2*mu). Determine B using the two boundary resets.
    b = interval(2*mu/v)
    quadratic = h/(2*mu)
    y1 = interval(K+k*q-quadratic*q**2)
    y2 = interval(L+ell*s-quadratic*(Q**2-S**2))
    a11 = iv.expm1(-b*interval(q))
    a21 = iv.exp(-b*interval(Q))-iv.exp(-b*interval(S))
    det = -a11*interval(s)-a21*interval(q)
    require(det.a > 0 or det.b < 0, "Boundary equations are singular")
    B = (a11*y2-a21*y1)/det
    return -interval(mu)*B-interval(v*quadratic), None


def audit_case(row, casefile):
    instance_id = row["instance_id"]
    data = read(casefile)
    require(sha(casefile) == row["instance_sha256"], "Input hash mismatch")
    require(all(Fraction(row["variables"][n]) == Fraction(row["reference_policy"][n]) for n in ("q","Q","S")),
            "Executable policy differs from the documented coordinates")
    require(data.get("metadata",{}).get("instance_id",casefile.stem) == instance_id, "Wrong instance ID")
    scaled_drift = abs(2*Fraction(data['mu'])*Fraction(data['M'])/Fraction(data['sigma_squared']))
    tiny = max(0,len(str(scaled_drift.denominator))-len(str(scaled_drift.numerator))) if scaled_drift else 0
    mp.dps = iv.dps = max(85,60+7*tiny)
    mu, v, h, K, k, L, ell, M, u, d = PARAM
    sub = {sym:interval(data[name]) for sym, name in zip(PARAM, KEYS)}
    cert = row["original_optimum_certificate"]
    if cert['method']=='section7_exact_rational_root':
        require(data['mu']==0, 'Exact polynomial certificate requires zero drift')
        root = {k:Fraction(v) for k,v in cert['band_and_multipliers'].items()}
        active = tuple(root[k]>0 for k in ('eta','tau','lambda'))
        require(root['q']<=root['Q']<root['S'], 'Incorrect rational band order')
        z = [root['eta'] if active[0] else root['q'],
             root['tau'] if active[1] else root['S']-root['Q'],
             root['lambda'] if active[2] else root['Q']-root['q']]
        f, _, cost, levels = equations(active,True)
        exact_sub = {a:sy.Rational(str(data[k])) for a,k in zip(PARAM,KEYS)}
        exact_sub.update({a:sy.Rational(b) for a,b in zip(AXES,z)})
        require(all(e.subs(exact_sub)==0 for e in f),'Nonzero exact Section 7 residual')
        interior = sub | {a:interval(b) for a,b in zip(AXES,z)}
        true_cost = interval(cost.subs(exact_sub))
        equal_resets = False
    else:
        active = tuple(cert["active"][key] for key in ("up", "down", "capacity"))
        require(all(type(x) is bool for x in active), "Invalid active-set marker")
        equal_resets = data['k']==data['ell']==0 and not any(active[:2])
        f, derivative, cost, levels = equations(active,data['mu']==0,equal_resets)
        interior = krawczyk(cert["root_box"], sub, f, derivative)
        true_cost = evaluate(cost, interior)
    left, right = map(Fraction, cert["optimum_interval"])
    require(interval(left) <= true_cost and true_cost <= interval(right), "Original optimum outside certificate")
    require(0 <= right-left <= Fraction(1,10**16), "Unexpected reported enclosure width")

    q, s, gap, S, eta, tau, lam = [evaluate(e, interior) for e in levels]
    require(q>0 and s>0 and (equal_resets or gap>=0) and eta>=0 and tau>=0 and lam>=0, "Policy or multiplier out of domain")
    require((active[0] or q<=sub[u]) and (active[1] or s<=sub[d]) and
            (active[2] or S<=sub[M]), "A primal upper bound fails")
    require(sub[K]-eta*sub[u]>0 and sub[L]-tau*sub[d]>0, "Lagrange-adjusted fixed cost not positive")
    require(sub[h]>0 and sub[v]>0 and sub[k]>=0 and sub[ell]>=0, "Paper assumptions on costs or variance fail")
    lower = Fraction(row["original_lower_bound"])
    upper = Fraction(row["original_upper_bound"])
    require(interval(lower)<=true_cost, "Published lower bound misses optimum")

    policy = row["reference_policy"]
    q0,Q0,S0 = (Fraction(policy[key]) for key in ("q","Q","S"))
    require(0<q0<=Q0<S0<=Fraction(data["M"]) and q0<=Fraction(data["u"]) and
            S0-Q0 <= Fraction(data["d"]), "Reported policy violates original control limits")
    recovered, exact = cost_from_ode(data,(q0,Q0,S0))
    lo,hi=map(Fraction,row["reference_cost_interval"])
    if exact is not None:
        require(lo<=exact<=hi, "Zero-drift exact objective differs")
    else:
        require(interval(lo)<=recovered and recovered<=interval(hi), "Nonzero-drift policy cost differs")
    # A verified feasible policy can give a tighter upper bound than direct
    # interval substitution over the root box. Check that upper endpoint
    # through either of the two independently established bounds.
    feasible_upper_ok = exact <= upper if exact is not None else recovered <= interval(upper)
    require(true_cost<=interval(upper) or feasible_upper_ok, "Published upper bound lacks support")
    epsilon=Fraction(row["optimal_policy_gap_upper"])
    require(epsilon>=hi-lower>=0, "Incorrect policy gap")
    if row["global_optimum_proved"]:
        require(lo==hi==lower and epsilon==0 and row['status']=='OPTIMAL','Invalid exact optimum claim')
    else:
        require(row['status']=='EPSILON_OPTIMAL','Incorrect status')
    require(float((lo+hi)/2)==float(row['objective_value']), 'Rounded objective disagrees with the certified cost')
    return dict(instance_id=instance_id, input_sha256=sha(casefile), 
                active_caps=dict(zip(('up','down','capacity'),active)), value_interval=[str(lower),str(upper)],
                policy_cost_interval=[str(lo),str(hi)], absolute_policy_gap_upper=str(epsilon),
                policy={k:policy[k] for k in ("q","Q","S")}, classification=row['status'])
