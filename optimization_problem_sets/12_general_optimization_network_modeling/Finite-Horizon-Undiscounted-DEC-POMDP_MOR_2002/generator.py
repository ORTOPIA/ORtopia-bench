#!/usr/bin/env python3
"""P0539 · Finite-Horizon-Undiscounted-DEC-POMDP

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    S, T = (5, 3) if smoke else (9, 6) if medium else (13, 9)
    nxt = np.empty((S, 4, 3), dtype=np.int16)
    p = np.empty_like(nxt)
    obs = np.empty((S, 4, 3, 4), dtype=np.int16)
    modes = rng.integers(0, 2, (S, 2))
    modes[:4] = [[0, 0], [0, 1], [1, 0], [1, 1]]
    reward = np.empty_like(nxt)
    for s in range(S):
        for act in range(4):
            first, second = divmod(act, 2)
            others = [k for k in range(S) if k != s]
            nxt[s, act] = [s, *rng.choice(others, 2, replace=False)]
            p[s, act] = rng.multinomial(16, [0.4, 0.35, 0.25]) + [11, 3, 2]
            for e, sp in enumerate(nxt[s, act]):
                weights = np.array(
                    [
                        (2.7 if o // 2 == modes[sp, 0] else 1) * (2.4 if o % 2 == modes[sp, 1] else 1)
                        for o in range(4)
                    ]
                )
                obs[s, act, e] = 1 + rng.multinomial(28, weights / weights.sum())
                reward[s, act, e] = (
                    5 * (first == modes[s, 0])
                    + 5 * (second == modes[s, 1])
                    + 4 * ((first ^ second) == (modes[s, 0] ^ modes[s, 1]))
                    + int(rng.integers(-3, 4))
                    + (sp != s) * (first - second)
                )
    return dict(
        states=S,
        horizon=T,
        initial_state=0,
        transition_denominator=32,
        observation_denominator=32,
        formulation="Finite, undiscounted two-agent team with persistent hidden condition and edge/decision-dependent joint signals. Each agent chooses an action using only its own private observation sequence.",
    ), dict(successor=nxt, transition=p, observation=obs, reward=reward)


def model_dimensions(d, a):
    """Count only the hidden states reachable by each joint-history layer."""
    horizon = d["horizon"]
    histories = (1 << horizon) - 1
    states = np.array([d["initial_state"]], dtype=np.int32)
    active = 0
    for t in range(horizon):
        active += (4**t) * len(states)
        states = np.unique(a["successor"][states])
    return 2 * histories + 4 * active, 4 * histories + active


def structure(d, a):
    S = d["states"]
    n = a["successor"]
    p = a["transition"]
    obs = a["observation"]
    distinct = all(len({tuple(sorted(zip(n[i, u], p[i, u]))) for i in range(S)}) > 1 for u in range(4))
    return dict(
        large_model_size=(min(model_dimensions(d, a)) > 1_000_000 if d["states"] >= 13 else True),
        horizon_strictly_smaller_than_state_space=d["horizon"] < S,
        stochastic_persistent_dynamics=bool(
            np.all(n[:, :, 0] == np.arange(S)[:, None]) and np.all(p > 0) and distinct
        ),
        full_private_observation_support=bool(np.all(obs > 0) and np.all(obs.sum(axis=-1) == 32)),
        genuine_joint_signals=bool(
            np.any(obs[:, :, :, 0] * obs[:, :, :, 3] != obs[:, :, :, 1] * obs[:, :, :, 2])
        ),
        complete_transition_law=bool(np.all(p.sum(axis=-1) == 32) and np.all(n >= 0) and np.all(n < S)),
    )


PROBLEM = "P0539"
EXTENSION = False
SCOPE = "有限期非折现分散式部分可观测控制"
DIFFERENCE = (
    "两名决策者只能利用各自私有观测历史选择动作；合成状态持续演化，联合信号取决于状态转移和动作。"
)
RETIRED_OPTIONS = {}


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
