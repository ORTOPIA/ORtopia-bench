#!/usr/bin/env python3
"""P0165 · 韧性配电与控制通信网络投资

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small=False, medium=False):
    groups, states = (2, 7) if small else (7, 128) if medium else (20, 3072)
    n = 5 + 2 * groups
    edges = [(0, 2), (0, 1), (2, 1), (0, 3), (2, 3), (2, 4), (0, 4)]
    new = [False, False, False, False, True, False, True]
    parents = [0, 2]
    for j in range(groups):
        a, b = 5 + 2 * j, 6 + 2 * j
        parent = int(rng.choice(parents))
        edges.extend(((parent, a), (a, b), (parent, b)))
        new.extend((False, False, True))
        parents.extend((a, b))
    for j in range(groups):
        a = 5 + 2*j
        targets = [b for b in range(5,n) if abs(b-a)>1 and (b,a) not in edges and (a,b) not in edges]
        if targets:
            edges.append((a,int(rng.choice(targets))))
            new.append(True)
    endpoints = np.array(edges, "i2")
    e = len(edges)
    new = np.array(new, "u1")
    harden = np.ones(e, "u1")
    harden[[1, 2]] = 1
    c = max(5, (n + 2) // 3)
    comm = [(0, i) for i in range(1, c)] + [(i, 1 + i % (c - 1)) for i in range(1, c)]
    # Random spanning tree with distinct communication alternatives.
    comm = [(int(rng.integers(i)),i) for i in range(1,c)]
    rest = [(i,j) for i in range(c) for j in range(i+1,c) if (i,j) not in comm]
    comm.extend(rest[j] for j in rng.permutation(len(rest))[:c-1])
    comm_new = np.arange(len(comm)) >= c - 1
    q = np.array([rng.integers(3, 8, n) for _ in range(3)], dtype="i2").T
    q[:, 1] = np.maximum(2, q[:, 0] + rng.integers(-1, 2, n))
    q[:, 2] = np.maximum(2, q[:, 0] + rng.integers(-1, 2, n))
    q[0] = 0
    var = rng.integers(2, 5, (n, 1))
    react = np.maximum(1, (q * var) // 4).astype("i2")
    react[0] = 0
    critical = np.zeros(n, "u1")
    critical[1:5] = 1
    critical[rng.choice(np.arange(5, n), size=max(1, groups // 3), replace=False)] = 1
    candidates = [3, 4, *[int(j) for j in range(6, n, 4)]]
    buses = np.array([0, *candidates], "i2")
    cap = np.array([q.sum(axis=0) + 5, *[q[j] + rng.integers(12, 32, 3) for j in candidates]], "i2")
    qcap = np.array(
        [react.sum(axis=0) + 4, *[react[j] + rng.integers(6, 22, 3) for j in candidates]], "i2"
    )
    rcost = rng.integers(4, 12, e)
    hcost = rng.integers(3, 13, e)
    rcost[[4, 6]] = [8, 10]
    hcost[[3, 5]] = [6, 7]
    gcost = rng.integers(12, 28, len(buses))
    gcost[0] = 0
    p_switch = rng.integers(0, 2, e, dtype="u1")
    p_switch[:7] = 0
    p_switch[2] = 1
    p_switch[new != 0] = 0
    # Source x^s=1 for existing undamaged links. Candidate switch investments
    # enable opening an otherwise-mandatory live line. All new power lines
    # have existing switch access as required by the source.
    cport = rng.integers(1, c, e, dtype="i2")
    gport = rng.integers(1, c, len(buses), dtype="i2")
    gen_dmg = np.zeros((states, e), "u1")
    com_dmg = np.zeros((states, len(comm)), "u1")
    gen_dmg[0, [1, 3]] = 1
    gen_dmg[1, [2, 5]] = 1
    existing = np.flatnonzero(~new.astype(bool))
    extras = existing[~np.isin(existing, [1, 2, 3, 5])]
    seen = {(gen_dmg[s].tobytes(), com_dmg[s].tobytes()) for s in (0, 1)}
    for s in range(2, states):
        while True:
            power = (rng.random(e) < rng.uniform(0.06, 0.22)).astype("u1")
            power[[1, 2]] = rng.integers(0,2,2)
            cd = (rng.random(len(comm)) < rng.uniform(0.025, 0.14)).astype("u1")
            key = power.tobytes(), cd.tobytes()
            if key not in seen:
                seen.add(key)
                break
        gen_dmg[s] = power
        com_dmg[s] = cd
    # Mutual impedance is nonzero and symmetric. Balanced phase factors give
    # exact algebraic coefficients a+b*sqrt(3) evaluated in the certificate.
    R = np.zeros((e, 3, 3), "i2")
    X = R.copy()
    for a in range(3):
        for b in range(a, 3):
            R[:, a, b] = R[:, b, a] = rng.integers(9, 19, e) if a == b else rng.integers(1, 5, e)
            X[:, a, b] = X[:, b, a] = rng.integers(7, 15, e) if a == b else rng.integers(1, 4, e)
    thermal = np.tile((q.sum(axis=0) + react.sum(axis=0) + 15), (e, 1)).astype("i2")
    for j, (i, k) in enumerate(edges):
        # Leaf-zone ratings differ from backbone ratings; local routes can
        # operate near their ratings under a change of supply direction.
        if k in (1, 3, 4):
            thermal[j] = q[k] + react[k] + rng.integers(1, 5, 3)
    trafo = (rng.random(e) < 0.24).astype("u1")
    trafo[0] = 1
    d = dict(
        nodes=n,
        scenarios=states,
        communication_nodes=c,
        phases=3,
        polygon=28,
        critical_fraction="1",
        total_fraction="9/10",
        lower_magnitude="19/20",
        upper_magnitude="21/20",
        transformer_share_lower="1/3",
        transformer_share_upper="5/3",
        domain="Original finite-scenario minimum common investment in power lines, switches, hardening, generators and communications. No artificial budget cap. Independent extreme-weather samples are exogenous. Balanced-voltage lossless phase approximation, endpoint conservation and conditional Ohm law follow the repaired source.",
        certificate_scope="Costs apply to the whole portfolio, including all weather. A feasible upper design must pass every physical and communication scenario. The lower uses necessary inequalities valid for any continuous operations. The candidate operational policy may restrict its search; these restrictions do not limit the full-model lower bound.",
    )
    data = dict(
        edge=endpoints,
        new=new,
        can_harden=harden,
        comm=np.array(comm, "i2"),
        new_comm=comm_new.astype("u1"),
        install_switch=p_switch,
        gen_bus=buses,
        gen_cap=cap,
        gen_qcap=qcap,
        control_switch=cport,
        control_gen=gport,
        critical=critical,
        demand=q,
        reactive=react,
        r=R,
        x=X,
        transformer=trafo,
        thermal=thermal,
        new_cost=rcost,
        protect_cost=hcost,
        switch_cost=rng.integers(2, 8, e),
        gen_cost=gcost,
        new_comm_cost=rng.integers(5, 13, len(comm)),
        protect_comm_cost=rng.integers(2, 9, len(comm)),
        weather_power=gen_dmg,
        weather_comm=com_dmg,
    )
    return d, {k: np.array(v, "<i2") if v.dtype.itemsize > 1 else v for k, v in data.items()}


def structure(d, a):
    existing = a["new"] == 0
    power = a["weather_power"].astype(bool)
    comm = a["weather_comm"].astype(bool)
    damage = np.column_stack((power, comm))
    source_buses = a["gen_bus"]
    critical = np.flatnonzero(a["critical"])
    # A critical bus without a local generator must use a nonlocal supply path.
    dependent = np.setdiff1d(critical, source_buses)
    # Existing lines and construction alternatives for two exposed critical loads.
    outages = []
    for bus in critical:
        incident = (a["edge"] == bus).any(axis=1)
        exposed = incident & existing
        if np.any(exposed & (a["can_harden"] > 0)) and np.any(incident & ~existing):
            isolated = np.all(power[:, exposed], axis=1)
            if isolated.any() and not isolated.all():
                outages.append(isolated)
    differentiated = any(
        np.any(left & ~right) and np.any(~left & right)
        for i, left in enumerate(outages)
        for right in outages[:i]
    )
    return dict(
        diverse_outage_counts=bool(np.ptp(a["weather_power"][:, 1:3].sum(axis=1)) > 0),
        alternative_links=len(a["edge"]) > 7 + 3 * ((d["nodes"] - 5) // 2),
        distinct_weather=bool(len(np.unique(damage, axis=0)) == d["scenarios"] > 1),
        common_portfolio_multiple_disasters=bool(differentiated),
        nonlocal_critical_load=bool(len(dependent) and np.all(a["demand"][dependent] > 0)),
        generation_and_line_investment=bool(
            np.any(a["gen_cost"] > 0)
            and np.any(~existing)
            and np.all(a["new_cost"] > 0)
            and np.all(a["protect_cost"] > 0)
        ),
        communication_outages=bool(np.any(comm) and np.any(~comm) and np.any(a["new_comm"])),
        mutual_impedance=bool(
            d["phases"] == 3 and np.all(a["r"][:, 0, 1] > 0) and np.all(a["x"][:, 0, 1] > 0)
        ),
    )


PROBLEM = "P0165"
EXTENSION = False
SCOPE = "有限天气情景下的共同电网投资与调度"
DIFFERENCE = "一套线路、开关、加固、发电和通信投资须通过每个天气情景的运行约束。沿用冻结模型的平衡电压、无损相位近似及条件欧姆定律。"
RETIRED_OPTIONS = {"--size": "11402", "--distinct-weather": None, "--independent-phase-dispatch": None}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
