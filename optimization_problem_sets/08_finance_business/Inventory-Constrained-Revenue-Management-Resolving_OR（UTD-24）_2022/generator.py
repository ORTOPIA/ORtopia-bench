import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def price_spec(tier, i):
    horizon = {"small":14, "medium":105, "large":945}[tier]+i*3
    intercept=6.15+i*.14
    slope=0.77+i*.06
    return dict(horizon=horizon, inventory=2*horizon+i, intercept=intercept,
                continuous_price_interval=[(intercept-4)/slope,(intercept-1)/slope],
                slope=0.77+i*.06, shock_tail=0.19+i*.025, demand_menu=[1,2,3,4],
                model="16: known demand, closed continuous price interval, four-price inner approximation")


def generate(seed, scale="large"):
    j=slot(seed,scale)
    rng=np.random.default_rng(seed)
    d=price_spec(scale,j)
    d.pop('demand_menu')
    d['model']='Closed continuous price interval, inventory dynamics over the full horizon'
    d['inventory']=int(rng.uniform(1.35,2.8)*d['horizon'])
    d['shock_tail']=rng.uniform(.13,.31)
    return d,{}


PROBLEM = "P0515"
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
