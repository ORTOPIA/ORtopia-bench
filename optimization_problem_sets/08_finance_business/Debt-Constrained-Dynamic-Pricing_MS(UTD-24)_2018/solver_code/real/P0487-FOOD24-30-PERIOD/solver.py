import sys, os, json, time, hashlib
import numpy as np
from fractions import Fraction

def main():
    t0 = time.time()
    try:
        left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    except Exception:
        left = 3600
    inp, outp = sys.argv[1], sys.argv[2]
    raw = open(inp, 'rb').read()
    inst = json.loads(raw)
    sha = hashlib.sha256(raw).hexdigest()
    hist = {int(float(k)): int(v) for k, v in inst["empirical_bid_histogram_cents"].items()}
    N = sum(hist.values())
    T = int(inst["horizon"]); Y = int(inst["inventory"]); B = int(round(float(inst["debt_cents"])))
    bids = sorted(hist)
    # candidate prices: positive support values (price == bid sells), plus never-sell price
    cands = [b for b in bids if b > 0]
    if not cands:
        cands = [max(bids) + 1]
    pmax = max(cands)
    cands.append(pmax + 1)  # zero sale probability option
    cnt = {p: sum(c for b, c in hist.items() if b >= p) for p in cands}
    lam = {p: cnt[p] / N for p in cands}
    M = min(Y, T)
    lo = B - (M + 1) * (pmax + 1)
    hi = B
    L = hi - lo + 1
    bgrid = np.arange(lo, hi + 1, dtype=np.int64)
    term = np.maximum(0.0, -bgrid.astype(float))
    # V[r][y] arrays, r = remaining periods
    Vprev = [term.copy() for _ in range(Y + 1)]
    policy = {}  # (r,y) -> int array of price per b index
    eps = 1e-9
    for r in range(1, T + 1):
        Vcur = [term.copy()]
        for y in range(1, Y + 1):
            nos = Vprev[y]
            sal = Vprev[y - 1]
            best = None; bestp = None
            for p in cands:  # ascending order; tie -> keep smaller price
                sh = np.empty(L)
                # value at b-p : index i-p
                sh[p:] = sal[:L - p]
                sh[:p] = sal[0]  # out-of-range low end (unreachable); approximate
                val = lam[p] * sh + (1 - lam[p]) * nos
                if best is None:
                    best = val; bestp = np.full(L, p, dtype=np.int64)
                else:
                    m = val > best + eps
                    best = np.where(m, val, best); bestp = np.where(m, p, bestp)
            Vcur.append(best)
            policy[(r, y)] = bestp
        Vprev = Vcur
    V0 = float(Vprev[Y][B - lo])
    # forward enumerate positive-probability reachable states, exact objective
    lamF = {p: Fraction(cnt[p], N) for p in cands}
    level = {(Y, B): Fraction(1)}
    table = []
    exp_eq = Fraction(0)
    psale = Fraction(0)
    for r in range(T, 0, -1):
        nxt = {}
        for (y, b), pr in sorted(level.items()):
            if y == 0:
                nxt[(y, b)] = nxt.get((y, b), 0) + pr
                continue
            p = int(policy[(r, y)][b - lo])
            table.append([r, y, b, p])
            q = lamF[p]
            if q > 0:
                k = (y - 1, b - p); nxt[k] = nxt.get(k, 0) + pr * q
            if q < 1:
                k = (y, b); nxt[k] = nxt.get(k, 0) + pr * (1 - q)
        level = nxt
    for (y, b), pr in level.items():
        if b <= 0:
            psale += pr
        exp_eq += pr * max(0, -b)
    obj = float(exp_eq)
    # revenue-max price for nonpositive debt (independent of b) as compact fallback
    nonpos = {}
    for (r, y), arr in policy.items():
        nonpos[f"{r},{y}"] = int(arr[0 - lo]) if 0 >= lo else int(arr[0])
    out = {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0487",
        "instance_sha256": sha,
        "decisions": {
            "policy_format": "rows [remaining_periods_including_current, stock, outstanding_debt_cents, price_cents]; price is posted before the customer's bid; sale iff bid >= price and stock > 0; debt decreases by price on sale",
            "units": "cents",
            "price_table": table,
            "nonpositive_debt_price_by_remaining_stock": nonpos,
            "default_rule": "for any state not listed (zero-probability), post nonpositive_debt_price_by_remaining_stock[remaining,stock] if debt<=0 else the max candidate price",
        },
        "objective": {
            "expected_terminal_equity_cents": obj,
            "dp_value_cents": V0,
            "repayment_probability": float(psale),
        },
    }
    with open(outp, "w") as f:
        json.dump(out, f, separators=(",", ":"))
    print("obj", obj, "dp", V0, "rows", len(table), "prepay", float(psale), "time", time.time() - t0)

if __name__ == "__main__":
    main()
