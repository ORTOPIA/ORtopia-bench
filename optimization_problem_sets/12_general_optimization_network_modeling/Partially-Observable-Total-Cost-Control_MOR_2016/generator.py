#!/usr/bin/env python3
"""P0540 · Partially-Observable-Total-Cost-Control

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

B = 1024

SCOPE = "full_undiscounted_partially_observed_total_cost"


def _draw(rng, smoke, medium=False):
    s = 8 if smoke else 64 if medium else 1024
    d = dict(
        levels=s,
        public_modes=s * s,
        initial_hidden_prior="1/2",
        initial_observation="Public mode is observed uniformly; initial binary indication has accuracy 3/4. Every mode and both initial signals are positive probability.",
        survival="1/2",
        discount=1,
        closing="On non-survival close with cost 1 or 2 by source hidden state, then move to zero absorbing cost.",
        scope=SCOPE,
        source_difference="One finite mixed-observability instantiation of the general Borel POMDP. Backlog and maintenance congestion become observed components of the state, while machine condition remains hidden. Actions move between public modes and change the full-rank health transition and informative signal kernel. Costs are synthetic, nonnegative. Independent absorption gives a finite undiscounted total cost.",
        declared_prior="Uniform public coordinates and independent uniform hidden condition",
    )
    n=3 if smoke else 5 if medium else 8
    d.update(hidden_states=n,initial_hidden_prior=[f'1/{n}']*n,
      initial_observation='Uniform public mode and noisy binary signal via the first sensor.',
      survival=str(int(rng.integers(13,16)))+'/16',
      closing='Pay closing_cost by latent state, then absorb at zero.',
      source_difference='Mixed-observability total cost. Condition has multiple levels, measurements binary. Normalize each action-specific transition by row sum.')
    hidden=np.stack([np.stack([rng.multinomial(40,rng.dirichlet(np.ones(n)*2)) for j in range(n)]) for _ in range(2)])
    hidden=hidden+1+64*np.eye(n,dtype=np.int64)[None,:,:]
    den=np.array([4*n,4*n+1])
    sensor=np.stack([rng.choice(np.arange(1,q),size=n,replace=False) for q in den])
    cost=rng.integers(1,5,(2,n,3),dtype='i4')
    cost[:,:,0]*=B
    cost[:,0,0]=[B,4*B]
    cost[:,1,0]=[4*B,B]
    step = np.arange(s, dtype="i4")
    return d, dict(
        backlog=step,
        congestion=step.copy(),
        transition_numerators=hidden,
        signal_one_numerators=sensor,
        signal_denominators=den,
        # Action-specific public shocks respectively increase backlog/release congestion, or complete backlog/add maintenance congestion.
        public_moves=np.array([[[1, 0], [0, -1]], [[-1, 0], [0, 1]]], "i1"),
        cost_coefficients=cost,
        closing_cost=B*np.arange(1,n+1,dtype="i4"),
    )


def structure(d, a):
    t = a["transition_numerators"]
    y = a["signal_one_numerators"]
    den = a["signal_denominators"]
    r = t.sum(axis=2)
    c = a["cost_coefficients"]
    return dict(
        no_belief_reset=bool(
            np.all(t > 0)
            and np.all(r[:, 0] == r[:, 1])
            and np.all(t[:, 0, 0] * t[:, 1, 1] > t[:, 1, 0] * t[:, 0, 1])
        ),
        distinct_dynamics=bool(np.any(r[0, 0] * t[1] != r[1, 0] * t[0])),
        informative_signals=bool(
            np.all(y > 0) and np.all(y < den[:, None]) and np.all(y[:, 0] != y[:, 1])
        ),
        state_dependent_actions=bool(
            c[0, 0, 0] < c[1, 0, 0] and c[0, 1, 0] > c[1, 1, 0] and c[0, 1, 2] > 0 and c[1, 0, 1] > 0
        ),
        nonzero_closing=bool(np.all(a["closing_cost"] > 0) and np.ptp(a["closing_cost"]) > 0),
        joint_public_state=d["public_modes"] == d["levels"] ** 2 and d["levels"] > 2,
    )


PROBLEM = "P0540"
EXTENSION = False
SCOPE = "full_undiscounted_partially_observed_total_cost"
DIFFERENCE = "One finite mixed-observability instantiation of the general Borel POMDP. Backlog and maintenance congestion become observed components of the state, while machine condition remains hidden. Actions move between public modes and change the full-rank health transition and informative signal kernel. Costs are synthetic, nonnegative. Independent absorption gives a finite undiscounted total cost.\n采用有限混合可观测状态，分开记录公开运营状态和隐藏设备状况。状态、观测随动作变化，吸收机制使非折现总成本有限。"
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
