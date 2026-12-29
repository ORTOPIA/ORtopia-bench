"""Self-contained P0210 solver for the CLI and evaluate_solution.py --solver."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np


def clear_market(d):
    """Certify the single-bus optimum by solving the active set over rationals."""
    r = d["responder"]
    N = len(d["upper"])
    S = set(d["outages"])
    K = len(S)
    assert K > 0 and K == len(d["outages"]) and r not in S
    U, q, c = [[F(str(v)) for v in d[t]] for t in ("upper", "quadratic", "linear")]
    u, a, b = [np.array(t, float) for t in (U, q, c)]
    Q = F(str(d["shortage_quadratic"])) / K
    B = F(str(d["shortage_linear"])) / K
    D = F(str(d["demand"]))
    ids = np.array(sorted(S))
    assert min(U) > 0 and min(c) >= 0 and min(q) > 0 and B >= 0 and Q > 0

    # With responder output y fixed, fill units up to a common marginal cost.
    # Each outage adds a convex penalty above the available response headroom.
    def point(y):
        head = u[r] - y
        low = 0
        high = max(b + 2 * a * u) + float(B) + 2 * float(Q) * max(u) + 1
        for _ in range(66):
            m = (low + high) / 2
            x = (m - b) / (2 * a)
            x[ids] = np.minimum(
                x[ids],
                np.maximum(
                    head,
                    (m - b[ids] - float(B) + 2 * float(Q) * head) / (2 * (a[ids] + float(Q))),
                ),
            )
            x = np.clip(x, 0, u)
            x[r] = y
            if np.sum(x) < float(D):
                low = m
            else:
                high = m
        grad = np.where(
            x[ids] < head - 1e-9,
            0,
            np.where(
                x[ids] > head + 1e-9,
                float(B) + 2 * float(Q) * (x[ids] - head),
                np.clip(m - b[ids] - 2 * a[ids] * head, 0, float(B)),
            ),
        )
        return b[r] + 2 * a[r] * y + np.sum(grad) - m, m, x

    low = max(0.0, float(D - sum(U) + U[r]))
    high = min(float(D), u[r])
    gl, _, x = point(low)
    if gl >= 0:
        y = low
    else:
        for _ in range(50):
            y = (low + high) / 2
            g, _, x = point(y)
            if g > 0:
                high = y
            else:
                low = y
    # Each generator output is affine in (lambda,y) within its identified segment.
    eq = [F(0), F(1), -D]
    dy = [-F(1), 2 * q[r], c[r]]
    parts = []
    for i in range(N):
        A = Y = C = F(0)
        hinge = 0
        if i == r:
            Y = F(1)
        else:
            diff = x[i] + y - u[r]
            if i in S and abs(diff) < 1e-8 and x[i] > 1e-8:
                hinge = 1
                Y = -F(1)
                C = U[r]
            elif x[i] < 1e-9:
                pass
            elif x[i] > u[i] - 1e-9:
                C = U[i]
            elif i in S and diff > 0:
                A = 1 / (2 * (q[i] + Q))
                Y = -2 * Q * A
                C = (2 * Q * U[r] - c[i] - B) * A
            else:
                A = 1 / (2 * q[i])
                C = -c[i] * A
            eq[0] += A
            eq[1] += Y
            eq[2] += C
            if hinge:
                dy[0] += 1
                dy[1] += 2 * q[i]
                dy[2] -= 2 * q[i] * U[r] + c[i]
            elif i in S and diff > 0:
                dy[0] += 2 * Q * A
                dy[1] += 2 * Q * (Y + 1)
                dy[2] += B + 2 * Q * (C - U[r])
        parts.append((A, Y, C))
    if y < 1e-9:
        yr = F(0)
    elif y >= u[r] - 1e-9:
        yr = U[r]
    else:
        yr = (dy[0] * eq[2] - dy[2] * eq[0]) / (dy[1] * eq[0] - dy[0] * eq[1])
    price = -(eq[2] + eq[1] * yr) / eq[0]
    p = [A * price + Y * yr + C for A, Y, C in parts]
    assert sum(p) == D and all(0 <= v <= cap for v, cap in zip(p, U))
    # Verify the exact balance and the KKT sign of each marginal residual,
    # including a subgradient on the shortage kink.
    total = F(0)
    slope_sum = F(0)
    for i, z in enumerate(p):
        total += z * (q[i] * z + c[i])
        if i == r:
            continue
        extra = F(0)
        marginal = 2 * q[i] * z + c[i]
        if i in S:
            sigma = z + yr - U[r]
            if sigma > 0:
                total += sigma * (Q * sigma + B)
                extra = 2 * Q * sigma + B
            elif sigma == 0:
                extra = max(0, min(B, price - marginal))
        slope_sum += extra
        residual = marginal + extra - price
        assert residual == 0 or (z == 0 and residual >= 0) or (z == U[i] and residual <= 0), (
            i,
            float(residual),
        )
    residual = c[r] + 2 * q[r] * yr + slope_sum - price
    assert residual == 0 or (yr == 0 and residual >= 0) or (yr == U[r] and residual <= 0)
    shortages = [max(0, p[i] + yr - U[r]) for i in d["outages"]]
    delta = [float(p[i] - s) for i, s in zip(d["outages"], shortages)]
    out = dict(base=list(map(float, p)), delta=delta, shortage=list(map(float, shortages)))
    return dict(decisions=out, objective=float(total), status="optimal")


def solve(d, time_limit=3600):
    """Eliminate unchanged generation and delta. Restore all responses for replay."""
    if d.get('problem') == 'P0210' and d.get('scale') in ('large', 'real'):
        return clear_market(d)
    import gurobipy as gp
    upper, q, c = (np.asarray(d[key], dtype=float) for key in ('upper', 'quadratic', 'linear'))
    out = np.asarray(d['outages'], dtype=int)
    n, s, r, D = len(upper), len(out), d['responder'], d['demand']
    with gp.Model('single_bus') as model:
        model.Params.OutputFlag = 0
        model.Params.Threads = 1
        model.Params.TimeLimit = float(time_limit)
        model.Params.FeasibilityTol = 1e-9
        model.Params.OptimalityTol = 1e-9
        model.Params.BarConvTol = 1e-12
        base = model.addMVar(n, ub=upper, name='base')
        lost = model.addMVar(s, name='shortage')
        model.addConstr(base.sum() == D)
        response = base[r] + base[out] - lost
        model.addConstr(response >= 0)
        model.addConstr(response <= upper[r])
        model.setObjective((q*base) @ base + c @ base +
                           (d['shortage_quadratic']*(lost @ lost) + d['shortage_linear']*lost.sum()) / s)
        model.optimize()
        if not model.SolCount:
            raise RuntimeError(f'No incumbent, Gurobi status {model.Status}')
        x, short = base.X, lost.X
        block = dict(base=x.tolist(), delta=(x[out]-short).tolist(), shortage=short.tolist())
        result = dict(status='optimal' if model.Status == gp.GRB.OPTIMAL else 'feasible',
                      decisions=block, objective=float(model.ObjVal))
        return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input_file', nargs='?', type=Path)
    parser.add_argument('answer_file', nargs='?', type=Path)
    parser.add_argument('--instance', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--time-limit', type=float, default=3600)
    args = parser.parse_args()
    if args.instance is None and args.output is None:
        args.instance, args.output = args.input_file, args.answer_file
    elif args.input_file or args.answer_file:
        parser.error('Choose either positional paths or --instance and --output')
    if not args.instance or not args.output:
        parser.error('Both the instance and output paths are required')
    result = solve(json.loads(args.instance.read_bytes()), args.time_limit)
    args.output.write_text(json.dumps(result, allow_nan=False) + '\n', encoding='utf-8')
