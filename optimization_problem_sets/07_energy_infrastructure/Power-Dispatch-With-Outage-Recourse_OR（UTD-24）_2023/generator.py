#!/usr/bin/env python3
"""P0210 · 统筹三台发电机的正常运行与一次故障响应

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
import numpy as np


def _draw(rng, small, medium=False):
    if small:
        n = 3
        f = np.arange(3)
        t = np.roll(f, -1)
        units = np.array([0, 1])
        out_g = np.array([-1, 0, -1])
        out_e = np.array([-1, -1, 1])
        e = 3
    else:
        nr, nc = (6, 8) if medium else (18, 24)
        n = nr * nc
        grid = rng.permutation(n).reshape(nr, nc)
        f = np.tile(grid.ravel(), 2)
        t = np.r_[np.roll(grid, -1, axis=0).ravel(), np.roll(grid, -1, axis=1).ravel()]
        e = len(f)
        units = rng.choice(n, size=31 if medium else 275, replace=False)
        ng, ne = (7, 9) if medium else (45, 50)
        out_g = np.r_[-1, rng.choice(len(units), ng, replace=False), np.full(ne, -1)]
        out_e = np.r_[-1, np.full(ng, -1), rng.choice(e, ne, replace=False)]
    demand = rng.uniform(0.16, 0.68, n)
    cap = rng.uniform(0.7, 1.4, len(units))
    cap *= 1.43 * demand.sum() / cap.sum()
    conduct = 1 / (rng.uniform(0.018, 0.071, e) + 1j * rng.uniform(0.105, 0.238, e))
    tap = rng.uniform(0.992, 1.009, e) * np.exp(1j * rng.uniform(-0.009, 0.009, e))
    b_ch = rng.uniform(0.002, 0.019, (2, e))
    # The local TeX file fixes every coefficient of a different, eight-variable QP.
    # Keep an explicit transcription separate from this AC extension.
    d = dict(
        formulation_id="ac_multibus_extension",
        fixed_tex_reference=dict(generators=3, demand=[1.,1.], pmax=[1.,1.,.25],
            outage=1, fixed_response=2, adjusted_response=3,
            linear=[0.,0.,2.],quadratic=[1.,1.,1.], shortage_linear=3.,shortage_quadratic=10.),
        buses=n,
        branches=e,
        generators=len(units),
        cases=len(out_g),
        frequency_limit=1.6,
        scope="Petra-Aravena section 3.1, equations (1)-(7), a common AC base dispatch with automatic saturated frequency response, voltage regulation, line and generator outages, shunt control and overload/imbalance recourse.",
        paper_difference="Synthetic meshed grid with independent branch physics, normal/emergency ratings, one controllable generator per generating bus, continuous shunts and two-slope piecewise linear costs. Rectangular complex AC current formulation is algebraically equivalent to polar power flow. Includes base and all listed N-1 contingencies.",
    )
    return d, dict(
        f=f.astype("i4"),
        t=t.astype("i4"),
        unit_bus=units.astype("i4"),
        out_g=out_g.astype("i4"),
        out_e=out_e.astype("i4"),
        p_load=demand,
        q_load=rng.uniform(0.16, 0.38, n) * demand,
        y=conduct,
        tap=tap,
        b_ch=b_ch,
        rating=rng.uniform(0.17, 0.65, e),
        emergency=rng.uniform(1.07, 1.24, e),
        pmax=cap,
        qmax=rng.uniform(0.40, 0.85, len(units)),
        qmin=-rng.uniform(0.25, 0.62, len(units)),
        alpha=rng.uniform(0.5, 1.55, len(units)),
        vlo=rng.uniform(0.935, 0.965, n),
        vhi=rng.uniform(1.035, 1.068, n),
        shunt=rng.uniform(0.018, 0.082, n),
        gen_price=rng.uniform(1.0, 4.0, len(units)),
        gen_increment=rng.uniform(0.7, 3.0, len(units)),
        gen_kink=rng.uniform(0.32, 0.72, len(units)) * cap,
        p_price=rng.uniform(49.0, 81.0, n),
        q_price=rng.uniform(25.0, 49.0, n),
        imb_kink=rng.uniform(0.026, 0.115, (2, n)),
        flow_kink=rng.uniform(0.027, 0.081, e),
        flow_price=rng.uniform(33.0, 62.0, e),
    )


def structure(d, a):
    f, t = a["f"], a["t"]
    g = a["out_g"]
    e = a["out_e"]
    n = d["buses"]
    pairs = np.minimum(f, t) * n + np.maximum(f, t)
    graph = sparse.coo_matrix((np.ones(len(f)), (f, t)), shape=(n, n)).tocsr()
    from scipy.sparse.csgraph import connected_components

    return dict(
        connected_meshed=bool(
            len(f) >= n
            and connected_components(graph, directed=False)[0] == 1
            and len(np.unique(pairs)) == len(f)
        ),
        distinct_single_failures=bool(
            g[0] == e[0] == -1 and np.all((g[1:] >= 0) ^ (e[1:] >= 0)) and len(set(zip(g, e))) == len(g)
        ),
        generator_and_line_outages=bool(max(g) >= 0 and max(e) >= 0),
        multiple_droop_responders=bool(
            len(a["alpha"]) >= 2 and min(a["alpha"]) > 0 and np.ptp(a["alpha"]) > 0.01
        ),
        spatial_tradeoff=bool(
            len(a["unit_bus"]) < n and np.all(a["p_load"] > 0) and np.ptp(a["gen_price"]) > 0.1
        ),
        lossy_transformers=bool(
            np.all(a["y"].real > 0) and np.all(a["y"].imag < 0) and np.any(abs(a["tap"] - 1) > 0.001)
        ),
        limited_voltage_and_flow=bool(
            np.all(a["rating"] > 0)
            and np.all(a["emergency"] > 1)
            and np.all(a["shunt"] > 0)
            and min(a["qmax"]) > 0
            and max(a["qmin"]) < 0
        ),
        no_dispatch_in_input=not any(k in a for k in ("dispatch", "start", "policy", "witness")),
    )


PROBLEM = "P0210"
EXTENSION = True
SCOPE = "Petra-Aravena section 3.1, equations (1)-(7), a common AC base dispatch with automatic saturated frequency response, voltage regulation, line and generator outages, shunt control and overload/imbalance recourse."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1000002"}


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


def generate_fixed(seed=None, scale="fixed"):
    """Return the fixed TeX LP/QP data. Seed is accepted for API parity."""
    if scale != "fixed":
        raise ValueError("The mathematical model defines only the fixed scale")
    d = dict(
        problem="P0210",
        formulation_id="tex_single_contingency_qp",
        scale="fixed",
        variable_order=["p_1_0","p_2_0","p_3_0","p_1_1","p_2_1","p_3_1","sigma_1","delta_1"],
        domains=["continuous"]*8,
        objective="minimize sum(q[i]*x[i]^2 + c[i]*x[i])",
        q=[1,1,1,0,0,0,10,0],
        c=[0,0,2,0,0,0,3,0],
        lower=[0,0,0,None,None,0,0,None],
        upper=[1,1,.25,None,None,.25,None,None],
        equality_labels=["base_balance","unit_1_outage","unit_2_unchanged","unit_3_response","contingency_balance"],
        Aeq=[
            [1,1,1,0,0,0,0,0],
            [0,0,0,1,0,0,0,0],
            [0,-1,0,0,1,0,0,0],
            [0,0,-1,0,0,1,0,-1],
            [0,0,0,1,1,1,1,0],
        ],
        beq=[1,0,0,0,1],
    )
    return d,{}


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    if scale == "fixed":
        return generate_fixed(seed, scale)
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
