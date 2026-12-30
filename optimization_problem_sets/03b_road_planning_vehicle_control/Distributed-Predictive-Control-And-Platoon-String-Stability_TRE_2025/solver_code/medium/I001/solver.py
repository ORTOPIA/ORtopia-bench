"""P0482 medium. Solve and certify each constant-speed prediction window.

The assumed input maintains the reference spacing. Zero sliding error and
zero nominal input minimize every nonnegative stage and terminal cost.
Check the tube and realized feedback with rational arithmetic.
"""

from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import sys


def solve(d):
    N = d["H"]
    dt, h, l, ki, beta = [F(str(d[key])) for key in ("dt", "h", "l", "ki", "beta")]
    p, v0 = map(F, d["nominal_state"])
    lead, speed = map(F, d["finite_test_drive"]["leader_origin"])
    f = d["finite_test_drive"]
    assert N == f["steps"] and d["t"] == 0 and f["leader_motion"] == "constant_velocity"
    assert (
        d["own_assumed_state"] == dict(motion="constant_velocity", origin=d["nominal_state"])
        and d["own_assumed_input"] == 0
    )
    assert (
        d["edges"] == [[0, 1]]
        and d["vehicles"] == [0, 1]
        and d["follower"] == 1
        and d["nearest_neighbor"] == 0
    )
    assert (
        d["neighbor_assumed_slide"] == 0
        and d["history"] == []
        and lead - p == l + h * v0
        and v0 == speed
    )
    assert F(d["Q"]) > 0 and F(d["R"]) > 0
    (A, B), (C0, D) = [[F(i) for i in row] for row in d["F"]]
    assert B == C0 and A > 0 and A * D > B * B
    assert (
        d["disturbance"] == [0, 0]
        and d["K"] == [-2, -3]
        and d["tube"]["generators"] == [[1, -1], [1, -2]]
    )
    w, z = map(F, d["tube"]["half_widths"])
    lo, hi = map(F, d["actual_input"])
    (pb, pt), (vb, vt) = [[F(i) for i in row] for row in d["actual_state_bounds"]]

    def tube(ep, ev):
        return abs(2 * ep + ev) <= w and abs(ep + ev) <= z

    def nxt(ep, ev, uu):
        return ep + dt * ev + dt * dt * uu / 2, ev + dt * uu

    assert lo + w + 4 * z <= 0 <= hi - w - 4 * z
    for aa in (-w, w):
        for bb in (-z, z):
            ep, ev = aa + bb, -aa - 2 * bb
            assert tube(ep, ev)
            for unom in (lo + w + 4 * z, hi - w - 4 * z):
                fb = -2 * ep - 3 * ev
                assert tube(ep + dt * ev + dt * dt * (fb + unom) / 2, ev + dt * fb)
    for j in range(2 * N + 1):
        pos = p + j * dt * v0
        leadpos = lead + j * dt * v0
        assert (
            pos - leadpos + l + h * v0 == 0
            and pb + w + z <= pos <= pt - w - z
            and vb + w + 2 * z <= v0 <= vt - w - 2 * z
        )
    p0, v1 = map(F, d["actual_state"])
    ep, ev = p0 - p, v1 - v0
    for j in range(N + 1):
        assert tube(ep, ev) and pb <= p + j * dt * v0 + ep <= pt and vb <= v0 + ev <= vt
        if j < N:
            control = d["K"][0] * ep + d["K"][1] * ev
            assert lo <= control <= hi
            ep, ev = nxt(ep, ev, control)

    return {
        "steps": N,
        "nominal_controls": {"repeat": d["own_assumed_input"], "count": N},
        "realized_control": "K applied to the current measured-minus-nominal state at every sample",
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable the solver's feasibility checks.")
    raw = Path(sys.argv[1]).read_bytes()
    packet = dict(
        schema_version="benchmark.template.v1",
        problem_id="P0482",
        instance_sha256=hashlib.sha256(raw).hexdigest(),
        decisions=solve(json.loads(raw)),
    )
    Path(sys.argv[2]).write_text(json.dumps(packet), encoding="utf8")
