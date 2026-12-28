"""Long-run continuous-time pricing. See longrun509.md for verification.
Only numerical proposal generation needs NumPy. Verification uses integers and rationals.
"""
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt
import base64
import struct
import zlib

Q = 10**15
R = 10**21
N = 65536
RULE = "continuous_workload_bellman_root"
POLICY = {"rule": RULE, "value_equation": "unique g such that q_g(0)=0",
          "duration": "max(sqrt(2*c*w), root of 2*t+q_g(w+t)=a)",
          "accept_below": "(a-g)^2/(2*c)", "price_if_accept": "a-t", "price_otherwise": "a"}


def parameters(data):
    a = F(data["utility_linear_coefficient_eighths"], 8)
    lam = F(data["arrival_rate_eighths"], 8)
    c = F(data["waiting_cost_quarter_units"], 4)
    cap = F(data["service_cap_minutes"])
    if (data.get("scope") != "long_run_continuous" or data["empty_initial_workload"] is not True
            or not (0 < c and 0 < lam and a/2 < cap < a and (a-1)*lam/(1+lam) > a-cap and cap >= 1)
            or data.get("utility_quadratic") != .5 or data.get("price_domain") != [0, a]
            or any(k in data for k in ("horizon_slots", "menu_duration_ticks", "ticks_per_minute"))
            or (a*Q).denominator != 1):
        raise ValueError("Parameters outside the conditions of the pricing theorem")
    return a, lam, c, cap


def _propose(data, n):
    """Shoot backwards in blocks. The numerical proposal has no authority in verification."""
    import numpy as np
    a, lam, c, cap = map(float, parameters(data))

    def shoot(g):
        b = (a-g)**2/(2*c)
        if b == 0:
            return np.full(n+1, g)
        h = b/n
        width = max(1, min(n, int((a-g)/2/h)))
        x = np.arange(n+1)*h
        q = np.empty(n+1)
        f = np.empty(n+1)
        q[n], f[n] = g, 0
        r = h/2
        end = n
        while end > 0:
            start = max(0, end-width)
            w = x[start:end]
            z = np.interp(w+a/2, x[end:]+q[end:]/2, x[end:])
            t = np.minimum(cap, np.maximum.reduce((z-w, np.sqrt(2*c*w), np.full_like(w, (a-g)/2))))
            j = np.clip(np.floor((w+t)/h).astype(int), end, n)
            d = w+t-x[j]
            fz = f[j]-d*(q[j]+(q[np.minimum(n,j+1)]-q[j])*d/(2*h))
            u = g-lam*(t*(a-t)+fz)
            for i in range(end-1, start-1, -1):
                f[i] = (f[i+1]+r*(q[i+1]+u[i-start]))/(1-r*lam)
                q[i] = u[i-start]+lam*f[i]
            end = start
        return q

    # Bracket from a short-duration feasible policy and the maximal rate a.
    # Refine on successively finer partitions to limit work.
    lo, hi = (a-1)*lam/(1+lam), a
    if n > 2048:
        mid = _propose(data, 2048)[-1]/Q
        lo, hi = max(lo, mid-0.0001), min(hi, mid+0.0001)
    flo, fhi = shoot(lo)[0], shoot(hi)[0]
    if not flo < 0 < fhi:
        raise ValueError("Cannot bracket the pricing root")
    for it in range(60):
        g = (lo+hi)/2 if it < 10 and n <= 2048 else (lo*fhi-hi*flo)/(fhi-flo)
        q = shoot(g)
        if abs(q[0]) < 5e-13 or hi-lo < 2e-14:
            break
        if q[0] < 0:
            lo, flo = g, q[0]
        else:
            hi, fhi = g, q[0]
    q[0] = 0
    return np.rint(q*Q).astype(np.int64).tolist()


def _encode(q):
    n = len(q)-1
    dd = [x+z-2*y for x,y,z in zip(q, q[1:], q[2:])]
    return {"cells": n, "scale": Q, "first_increment": q[1],
            "second_differences_i64le_zlib_b64": base64.b64encode(
                zlib.compress(struct.pack(f"<{n-1}q", *dd), 9)).decode("ascii")}


def _decode(mesh):
    n = mesh["cells"]
    if type(n) != int or not 1024 <= n <= 262144 or mesh["scale"] != Q:
        raise ValueError("Unsupported certificate size or scale")
    packed = base64.b64decode(mesh["second_differences_i64le_zlib_b64"], validate=True)
    dz = zlib.decompressobj()
    try:
        raw = dz.decompress(packed, 8*(n-1)+1)
    except zlib.error as exc:
        raise ValueError("Invalid certificate compression") from exc
    if len(raw) != 8*(n-1) or not dz.eof or dz.unused_data:
        raise ValueError("Unexpected certificate payload")
    step = mesh["first_increment"]
    if type(step) != int or step < 0:
        raise ValueError("Invalid first increment")
    q = [0, step]
    for (dd,) in struct.iter_unpack("<q", raw):
        step += dd
        if step < 0:
            raise ValueError("Nonmonotone certificate")
        q.append(q[-1]+step)
    return q


def _enclose(data, q):
    a, lam, c, cap = parameters(data)
    n, g = len(q)-1, F(q[-1], Q)
    if not a-cap < g < a or q[0] != 0:
        raise ValueError("Invalid boundary data")
    b, A = (a-g)**2/(2*c), (a-g)/2
    h = b/n
    H, D = h.numerator, h.denominator
    step = 2*H*Q
    inverse = [i*step + v*D for i,v in enumerate(q)]
    area = [0]*(n+1)
    for j in range(n):
        area[j+1] = area[j] + q[j]+q[j+1]
    L = F(max(v-u for u,v in zip(q,q[1:])), Q)/h
    # Lipschitz constant for the optimal post-arrival gain derivative.
    k = c/A
    M = L*(2+k) + (2*k+L*(1+k))*k + 2*A*c*c/A**3
    # Invert z+q(z)/2=w+a/2 EXACTLY. Only the participation threshold
    # uses an enclosure: round sqrt upwards by less than 1/R.
    int_a = int(a*Q)*D
    sq = 2*c*h*R**2
    sn, sd = sq.numerator, sq.denominator
    lo = hi = 0
    for i in range(n):
        key = step*i + int_a
        j = bisect_right(inverse, key)-1
        if j >= n:
            t = A
        else:
            t = h*(j-i+F(key-inverse[j], inverse[j+1]-inverse[j]))
        y = F(isqrt((i*sn)//sd)+1, R)
        t = max(t, y)
        if t > cap:
            raise ArithmeticError("Duration outside cap")
        j = min(n, i+int(t/h))
        d = t-(j-i)*h
        integral = h*(area[j]-area[i])/(2*Q) + d*q[j]/Q
        if j < n:
            integral += d*d*(q[j+1]-q[j])/(2*h*Q)
        e = F(q[i], Q) + lam*(t*(a-t)-integral) - g
        lo, hi = min(lo,e), max(hi,e)
    # Lower bound uses the admissible rounded duration at nodes.
    # Upper bound covers the exact maximizing duration at every node.
    pad = lam*M*h*h/8
    err = lam*(a+2*cap+g)/R
    def down(x):
        return (x*Q).__floor__()
    return {"lower_ticks":down(g+lo-pad), "upper_ticks":-down(-g-hi-pad-err),
            "scale":Q, "node_error_ticks":[down(lo),-down(-hi-err)],
            "interpolation_error_ticks":-down(-pad)}


def solve(data):
    mesh = _encode(_propose(data, N))
    interval = _enclose(data, _decode(mesh))
    proof = {"mesh":mesh, "enclosure":interval}
    return {"variables":dict(POLICY), "proof":proof, "value":bounds(proof)}


def bounds(proof):
    from math import nextafter, inf
    e = proof["enclosure"]
    return [nextafter(e["lower_ticks"]/Q,-inf),nextafter(e["upper_ticks"]/Q,inf)]


def verify(data, variables, proof):
    if variables != POLICY:
        raise ValueError("Unrecognized pricing policy")
    e = _enclose(data, _decode(proof["mesh"]))
    if proof["enclosure"] != e or e["upper_ticks"]-e["lower_ticks"] > Q//10**7:
        raise ValueError("Incorrect or insufficiently tight long-run enclosure")
    return True


def numerical_pricer(data, proof):
    """Return a callable approximation. Evaluate the exact root policy by refining
    the enclosure. The certificate concerns the real-valued feedback in the note.
    """
    from math import sqrt, nextafter, inf, isfinite
    a, _, c, cap = map(float, parameters(data))
    q = [v/Q for v in _decode(proof["mesh"])]
    n, g = len(q)-1, q[-1]
    b = (a-g)**2/(2*c)
    h = b/n
    knots = [j*h+v/2 for j,v in enumerate(q)]
    def price(w):
        if not isfinite(w) or w < 0:
            raise ValueError("Invalid workload")
        if w >= b:
            return a
        key = w+a/2
        j = bisect_right(knots, key)-1
        t = (a-g)/2 if j >= n else h*(j+(key-knots[j])/(knots[j+1]-knots[j]))-w
        p = a-min(cap, max(t, sqrt(2*c*w)))
        # Round toward admission at indifference.
        while F.from_float(a-p)**2 < 2*F.from_float(c)*F(w):
            p = nextafter(p, -inf)
        return p
    return price
