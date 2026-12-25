"""Price odd cuts in the pair projection and certify the matching cost.

Usage: python solve.py instance.json solution.json
"""

import json, sys, hashlib
from pathlib import Path
import networkx as nx
import numpy as np
from scipy.optimize import milp, linprog, Bounds, LinearConstraint
import model as M


def solve(d):
    cat = M._route_catalogs(d)
    S = d["shared"]
    D = d["dedicated"]
    I = {o: i for i, o in enumerate(d["orders"])}
    assert len(I) == 2 * (len(D) + len(S)) == 54
    ds = sorted(S, key=lambda x: S[x]["latest_arrival"])
    sa = ds[-1]
    da = next(iter(D))
    assert all(
        vv["capacity"] == 2 and vv["arc_cost"] == d["travel_time"]
        for vv in [*S.values(), *D.values()]
    )
    assert all(
        all(
            z[key] == S[sa][key]
            for key in ["destination", "earliest_depot", "direct_cost", "to_depot_cost"]
        )
        for z in S.values()
    )
    assert d["detour_compensation"] == 0.8 and d["order_compensation"] == 3
    assert all(type(w0) == int for r in d["travel_time"].values() for w0 in r.values())
    assert set(I) == {j["node"] for j in d["orders"].values()}
    E = [
        (i, j, g, x)
        for g, h in enumerate([sa, da])
        for (i, j), x in M._best_pairs(cat[h], I).items()
    ]
    f = sum(x["fixed_cost"] for x in D.values())
    c = [
        (4 * (x.road_cost - S[sa]["direct_cost"]) + 30 if g == 0 else 5 * x.road_cost)
        for i, j, g, x in E
    ]
    A = np.array(
        [[int(l in [i, j]) for i, j, g, x in E] for l in range(54)]
        + [[int(g == 0) for i, j, g, x in E]],
        np.int64,
    )
    b = np.array([1] * 54 + [len(ds)], np.int64)
    due = sorted(set(S[z]["latest_arrival"] for z in ds))
    B = [[-int(g == 0 and x.end_time <= h) for i, j, g, x in E] for h in due]
    h = [-sum(S[z]["latest_arrival"] <= t for z in ds) for t in due]
    cuts = []

    def lower(z):
        # Round dual prices and charge the worst row violation once per selected route.
        # Every feasible cover uses all vehicles by capacity saturation.

        scale = 10**7
        y = np.rint(z.eqlin.marginals * scale).astype("int64")
        w = np.minimum(0, np.rint(z.ineqlin.marginals * scale).astype("int64"))
        err = max(0, int(max(y @ A + w @ np.array(B) - np.array(c) * scale)))
        n = int(y @ b + w @ np.array(h)) - (len(ds) + len(D)) * err
        lb = f * 5 + (n + scale - 1) // scale
        return dict(
            lb=lb / 5,
            scale=scale,
            prices=y.tolist(),
            penalties=w.tolist(),
            error=err,
            odd_cuts=cuts,
        )

    for run in range(80):
        z = linprog(c, A_eq=A, b_eq=b, A_ub=B, b_ub=h, method="highs")
        assert z.success
        t = lower(z)

        # A minimum odd cut on the pair graph separates blossom inequalities.
        G = nx.Graph()
        G.add_nodes_from(range(54))
        for (i, j, _, _), z0 in zip(E, z.x):
            if z0 > 1e-9:
                G.add_edge(i, j, capacity=G.get_edge_data(i, j, {}).get("capacity", 0.0) + z0)
        T = nx.gomory_hu_tree(G)
        adds = []
        for i, j, wt in list(T.edges(data="weight")):
            if wt >= 1 - 1e-7:
                continue
            T.remove_edge(i, j)
            r = nx.node_connected_component(T, i)
            T.add_edge(i, j, weight=wt)
            if len(r) % 2 and nx.cut_size(G, r, weight="capacity") < 1 - 1e-7:
                adds.append(r)
        if not adds:
            break
        for r in adds:
            cuts.append(sorted(r))
            B.append([int(i in r and j in r) for i, j, g, x in E])
            h.append(len(r) // 2)
    z = milp(
        c,
        integrality=1,
        bounds=Bounds(0, 1),
        constraints=[LinearConstraint(A, b, b), LinearConstraint(B, -np.inf, h)],
        options=dict(mip_rel_gap=0),
    )
    if not z.success:
        raise ValueError(z.message)
    chosen = [[x for (i, j, g, x), u0 in zip(E, z.x) if g == g0 and u0 > 0.5] for g0 in (0, 1)]
    pick = dict(zip(ds, sorted(chosen[0], key=lambda item: item.end_time)))
    pick.update(zip(D, chosen[1]))
    dec = {
        f"route[{vid},{i}]": int(x == pick[vid])
        for vid, R in cat.items()
        for i, x in enumerate(R)
    }
    upper = round(5 * sum(M._route_price(d, vid, x) for vid, x in pick.items())) / 5
    if upper != t["lb"]:
        raise ArithmeticError("Odd-set lower bound did not close")
    return dict(decisions=dec, objective_value=upper)


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes()
    answer = solve(json.loads(data))
    answer["instance_sha256"] = hashlib.sha256(data).hexdigest()
    Path(sys.argv[2]).write_text(json.dumps(answer, allow_nan=False), encoding="utf8")
