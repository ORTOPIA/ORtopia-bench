"""Rebuild the P0540 large integer proof and infinite-policy bounds."""

import numpy as np
from common import source


def solve540(d, folder):
    engine = source(540, "solver_code/large/H001/belief540.py")
    with np.load(folder / "data.npz", allow_pickle=False) as z:
        a = {k: z[k] for k in z}
    scale = 4096
    n = d["public_modes"]
    for g in (16, 32):
        kernel = engine.outcomes(a, g)
        L = np.zeros((n, g + 1), dtype="i4")
        U = np.full((n, g + 1, 2), 16 * engine.B * scale, dtype="i4")
        P = np.zeros((n, g + 1), dtype="u1")
        for sweep in range(26):
            if sweep in [0, 5, 9]:
                err = 0
                for ids in engine.blocks(n, g):
                    geo = engine.geometry(d, a, ids)
                    _, p = engine.lower_backup(a, g, scale, L, geo, kernel)
                    P[ids] = p
                    if sweep:
                        err = max(
                            err,
                            int(
                                np.max(engine.upper_backup(a, g, scale, U, p, geo, kernel) - U[ids])
                            ),
                        )
                if err:
                    np.add(U, 2 * err + 2, out=U)
                    np.minimum(U, 16 * engine.B * scale, out=U)
            for ids in engine.blocks(n, g):
                geo = engine.geometry(d, a, ids)
                low, _ = engine.lower_backup(a, g, scale, L, geo, kernel)
                upper = engine.upper_backup(a, g, scale, U, P[ids], geo, kernel)
                if (low < L[ids]).any() or (upper > U[ids]).any():
                    raise ValueError("certificate iteration")
                L[ids] = low
                U[ids] = upper
        lo = engine.verify(d, a, g, scale, L)
        hi = engine.verify(d, a, g, scale, U, P)
        print("infinite P0540", g, float(lo), float(hi), float((hi - lo) / hi), flush=True)
        if 0 < lo <= hi and 100 * (hi - lo) < hi:
            break
    assert lo <= hi
    proof = folder / "proof.npz"
    if proof.exists():
        with np.load(proof, allow_pickle=False) as z:
            assert all(
                np.array_equal(z[k], v) for k, v in [("lower", L), ("upper", U), ("policy", P)]
            )
    else:
        with proof.open("xb") as f:
            np.savez_compressed(f, lower=L, upper=U, policy=P)
    return dict(
        kind="infinite_optimum_bounds",
        score=[float(lo), float(hi)],
        exact=[str(lo), str(hi)],
        policy="proof.npz",
        grid=g,
        scale=scale,
        method="Information relaxation below and infinite observable controller above.",
    )
