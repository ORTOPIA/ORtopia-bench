#!/usr/bin/env python3
"""P0467 · 多类别排队系统的队列份额分配与拥堵控制问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

H = 1 << 20

R = 1024


def _draw(rng, small, medium=False):
    n = 11 if small else 2047 if medium else 1000019
    per = rng.permutation(n)

    def draw(a, b):
        return rng.integers(a, b + 1, n, dtype="<i4")

    h = dict(
        service_ticks=(H + per * (1 if not small else 71023)).astype("<i4"),
        traffic_mass=draw(16, 52),
        patience_ratio_ticks=np.where(draw(0, 1) == 0, draw(185, 462), draw(1515, 1872)).astype("<i4"),
        environment_sign=(2 * draw(0, 1) - 1).astype("<i4"),
        raw_drift_mass=draw(-100, 646),
        environment_service_percent=draw(2, 12),
        environment_patience_percent=draw(4, 23),
    )
    # Reversible generator Q_ij=c_ij/pi_i with irregular conductances.
    pi=rng.dirichlet([3.,5.,4.,6.])
    c=rng.uniform(.02,.21,(4,4))
    Q=(c+c.T)/pi[:,None]
    Q-=np.diag(Q.sum(axis=1))
    z=rng.uniform(-1,1,4)
    z-=pi@z
    z/=np.max(abs(z))
    h.update(environment_Q=Q,environment_value=z,stationary=pi)
    d = dict(
        problem="P0467",
        classes=n,
        service_scale=H,
        ratio_scale=R,
        source_cost_power=2,
        cost_scale=n,
        markov_environment="Four-state CTMC with row generator environment_Q, stationary distribution stationary and centered environment_value. Source alpha=1 retains independent and shared Brownian noise.",
        source_primitives="For environment value z, mu_i(z)=(service_ticks_i/H)*(1+z*service_pct_i/100), gamma_i(z)=(service_ticks_i/H)*(ratio_ticks_i/R)*(1+z*patience_pct_i/100). Set rho_i=traffic_mass_i/sum(traffic_mass), h_i=environment_sign_i*rho_i*(service_ticks_i/H)/4, lambda_i(z)=rho_i*mu_i(z)+z*h_i. hat_mu_i(z)=0, hat_lambda_i(z)=(service_ticks_i/H)*raw_drift_mass_i/sum(traffic_mass).",
        approximation_scope="The source diffusion limit (2.12) for every adapted admissible control. Queueing systems before the diffusion limit are outside the selected paper model.",
        scope="Full average quadratic queue cost (2.12) with shared Markov environmental noise, individual independent Brownian innovations, state feedback and nonanticipative allocations.",
        paper_difference="The synthetic four-state environment, all-distinct service speeds, two separated bands of abandonment-to-service ratios and the heterogeneous critical traffic shares instantiate source assumptions. Initial state is zero. All allocations on the entire simplex are admissible.",
        data_file="data.npz",
    )
    return d, h


def structure(d, a):
    p = a["patience_ratio_ticks"]
    return dict(
        multiple_service_speeds=np.ptp(a["service_ticks"]) > 0,
        unequal_patience=p.min() < R < p.max(),
        shared_environment=np.ptp(a["environment_sign"]) > 0,
        positive_traffic=a["traffic_mass"].min() > 0,
    )


PROBLEM = "P0467"
EXTENSION = False
SCOPE = "Full average quadratic queue cost (2.12) with shared Markov environmental noise, individual independent Brownian innovations, state feedback and nonanticipative allocations."
DIFFERENCE = ""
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
