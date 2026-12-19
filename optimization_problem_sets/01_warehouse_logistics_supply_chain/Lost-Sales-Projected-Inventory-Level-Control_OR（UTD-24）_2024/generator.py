import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def lost_spec(tier, i):
    h = {"small":11,"medium":90,"large":840}[tier]+i*3
    return dict(horizon=h, order_cap=3+i%2, lead_time=1, demand=[0,1,2],
                masses=[0.19+i*.035,0.37-i*.025,0.44-i*.01],
                holding=1.+i*.23,lost=3.6+i*.37,
                model="20: finite-horizon integer orders for the full-policy problem; source PIL and infinite average bounded separately")


def generate(seed, scale="large"):
    j=slot(seed,scale)
    rng=np.random.default_rng(seed)
    d=lost_spec(scale,j)
    d.pop('order_cap')
    d.update(lead_time=int(rng.integers(2,6)),demand=[0,1,2,4,7],masses=rng.dirichlet(np.ones(5)*3).tolist(),model='Infinite average lost sales, nonnegative real orders, horizon is a diagnostic prefix only.')
    return d,{}


PROBLEM = "P0519"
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
