"""Evaluate or replay full-law Bellman comparisons for the three P0534 cases."""

import json
import numpy as np
from common import blob, sha
from run import write_new
from residual534 import evaluate
from obstacle534 import terminal

GRIDS = [(299, 38, 32, 0.0), (385, 51, 43, 0.0), (432, 56, 46, 0.5), (476, 109, 89, 0.25)]


def manifest(folder):
    return {p.name: sha(p.read_bytes()) for p in sorted(folder.glob("t???.npy"))}


def solve(case, folder, mode):
    d = case["parameters"]
    audits = []
    assert d["T"] == 100
    for k, (m, n, j, offset) in enumerate(GRIDS):
        partial = k == 3
        file = folder / ("early.json" if partial else f"audit{k}.json")
        if mode != "fit":
            a = json.loads(file.read_bytes())
            a.setdefault("offset", 0.0)
        if mode == "fit" or (mode == "replay" and k in (2, 3)):
            b = evaluate(
                d,
                m=m,
                n=n,
                j=j,
                folder=folder,
                replay=k > 0,
                offset=offset,
                early=7 if partial else None,
            )
            if mode == "fit":
                a = b
                write_new(file, blob(a))
            else:
                assert blob(a) == blob(b)
        assert a["grid"] == [170, 22, 18, m, n, j] and a["offset"] == offset
        assert [z[0] for z in a["losses"]] == list(range(7 if partial else 99, 0, -1))
        assert np.min(a["losses"]) >= 0.0
        audits.append(a)
    raw = audits[0]
    European = terminal(d)
    center = raw["terminal"] + raw["premium"]
    assert abs(European - raw["terminal"]) < 1.0e-6
    estimates = []
    for a in audits[:3]:
        assert abs(a["terminal"] + a["premium"] - center) < 1.0e-10
        z = np.asarray(a["losses"])[:, 1:3]
        estimates.append(z)
        assert np.allclose(
            center + np.array([-1, 1]) * (z.sum(axis=0) + a["terminal_loss"] + a["tail_loss"]),
            a["score"],
            rtol=0,
            atol=1.0e-9,
        )
    estimates.append(np.vstack((estimates[-1][:-7], np.asarray(audits[3]["losses"])[:, 1:3])))
    envelope = np.max(estimates, axis=0).sum(axis=0)
    allowance = np.maximum(0.001, 2 * np.ptp(estimates, axis=0).sum(axis=0))
    terminal_loss = np.max([a["terminal_loss"] for a in audits[:3]], axis=0)
    tail = max(a["tail_loss"] for a in audits[:3])
    width = envelope + allowance + terminal_loss + tail
    decline = max(0.0, d["strike"] - d["initial_stock"])
    bounds = np.maximum(decline, center + np.array([-1, 1]) * width)
    digests = manifest(folder)
    assert len(digests) == 99
    return dict(
        kind="affine_bellman_residual_numeric",
        score=bounds,
        formal_integration_error=False,
        coefficient_sha256=digests,
        diagnostics=audits,
        terminal_inversion=European,
        center=center,
        quadrature_allowance=allowance,
        date_envelope=envelope,
        terminal_loss=terminal_loss,
        tail_loss=tail,
        policy="Greedy immediate exercise, continuation or hold to maturity",
    )
