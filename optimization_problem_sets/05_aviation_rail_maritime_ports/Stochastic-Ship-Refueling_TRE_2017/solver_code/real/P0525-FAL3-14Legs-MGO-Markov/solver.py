import sys, os, json, hashlib, time
from fractions import Fraction
import numpy as np

def main():
    t0 = time.time()
    inst_path, out_path = sys.argv[1], sys.argv[2]
    try:
        _ = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    except Exception:
        pass
    raw = open(inst_path, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    d = json.loads(raw)
    prices = d['prices_cents']; dem = d['demand_mt']; V = int(d['capacity_mt']); q0 = int(d['initial_mt'])
    tw = d['transition_weights']
    n = len(prices)
    L = n - 1
    # Transition probability matrices (row-normalized)
    P = []
    for m in tw:
        a = np.array(m, dtype=float)
        P.append(a / a.sum(axis=1, keepdims=True))
    grid = np.arange(V + 1)
    # u[k][q] value at call i (k price index), q integer 0..V
    u_next = np.zeros((len(prices[n - 1]), V + 1))
    S = [None] * L
    for i in range(L - 1, -1, -1):
        cs = dem[i]; cmax = max(cs); w = 1.0 / len(cs)
        # Eu[k'](y) for y in [cmax, V]: mean over c of u_next[k'][y-c]
        ys = np.arange(cmax, V + 1)
        Ec = np.zeros((u_next.shape[0], len(ys)))
        for c in cs:
            Ec += w * u_next[:, ys - c]
        G = P[i] @ Ec  # (K_i, len(ys))
        K = len(prices[i])
        u = np.zeros((K, V + 1))
        Si = []
        for k in range(K):
            p = prices[i][k]
            f = p * ys + G[k]
            j = int(np.argmin(f))
            s = int(ys[j])
            Si.append(s)
            # for q<=s : y=s ; for q>s: y=q (q>=s>=cmax)
            yq = np.maximum(grid, s)
            u[k] = p * (yq - grid) + G[k][yq - cmax]
        S[i] = Si
        u_next = u
    dp_val = float(u_next[0][q0])
    # exact forward evaluation with Fractions over reachable states
    Pf = []
    for m in tw:
        Pf.append([[Fraction(x, sum(r)) for x in r] for r in m])
    dist = {(0, q0): Fraction(1)}
    exp_cost = Fraction(0)
    reach = []
    for i in range(L):
        cs = dem[i]; w = Fraction(1, len(cs))
        reach.append(sorted(dist.keys()))
        nd = {}
        for (k, q), pr in dist.items():
            assert 0 <= q <= V
            x = max(0, S[i][k] - q, max(cs) - q)
            assert q + x <= V and q + x >= max(cs)
            exp_cost += pr * x * prices[i][k]
            for k2, pk in enumerate(Pf[i][k]):
                if pk == 0: continue
                for c in cs:
                    key = (k2, q + x - c)
                    nd[key] = nd.get(key, 0) + pr * pk * w
        dist = nd
    obj = float(exp_cost)
    table = []
    for i in range(L):
        for (k, q) in reach[i]:
            table.append({"call_index": i, "price_index": k, "inventory_mt": q,
                          "buy_mt": max(0, S[i][k] - q)})
    out = {
        "schema_version": "benchmark.template.v1",
        "problem_id": d.get("problem", "P0525"),
        "instance_sha256": sha,
        "decisions": {
            "policy_type": "base_stock_order_up_to",
            "rule": "buy(call_index, price_index, inventory_mt) = max(0, order_up_to_mt[call_index][price_index] - inventory_mt); valid for any continuous inventory_mt in [0, capacity_mt]; call_index and price_index 0-based; quantities in metric tons",
            "order_up_to_mt": S,
            "units": {"quantity": "mt", "price": "cents per mt", "cost": "cents"},
            "reachable_state_table": table,
        },
        "objective": {
            "expected_total_purchase_cost_cents": obj,
            "expected_total_purchase_cost_currency": obj / 100.0,
            "expected_total_purchase_cost_cents_exact_fraction": f"{exp_cost.numerator}/{exp_cost.denominator}",
            "dp_value_cents": dp_val,
        },
    }
    with open(out_path, 'w') as f:
        json.dump(out, f)
    print("obj cents", obj, "dp", dp_val, "reachable", len(table), "time", time.time() - t0)

if __name__ == "__main__":
    main()
