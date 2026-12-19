import numpy as np


def generate(seed, scale="large"):
    r=np.random.default_rng(seed)
    side=r.uniform(.8,1.7,2)
    return dict(domain='continuous_rectangle',sides=side.tolist(),area=float(np.prod(side)),location='continuous independent uniform',service_times=[.25,.75,1,2],service_probabilities=[.125,.25,.5,.125],arrival_rate=r.uniform(.15,.24),server_count=1,speed=1,diagnostic_arrivals={'small':512,'medium':16384,'large':1000003}[scale],objective='Steady-state expected time in system. Arbitrary nonanticipating dispatch with no preemption.'),{}


def generate_oracle(secret_rng,d,a):
    n=d['diagnostic_arrivals']
    return dict(interarrival=secret_rng.exponential(1/d['arrival_rate'],n),location=secret_rng.random((n,2))*d['sides'],service=secret_rng.choice(d['service_times'],size=n,p=d['service_probabilities']))


PROBLEM = "P0527"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
