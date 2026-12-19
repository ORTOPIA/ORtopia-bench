import random


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def generate(seed, scale="large"):
    rng=random.Random(seed)
    a=rng.randrange(5,75)*64
    b=a*rng.randrange(10,101)
    m=a*rng.randint(1,5)//8
    s=m+a*rng.randint(2,8)//8
    U=rng.uniform(b/(2*a),b/(a+m))
    j=slot(seed,scale)
    demand=dict(family='gain_seeking_reference_price',b=b,a=a,eta_plus=s,eta_minus=m,U=U)
    return dict(instance_id=f'{scale}_{j+1:02}',b=b,a=a,eta_plus=s,eta_minus=m,U=U,alpha=rng.randint(2,7)/8,gamma=rng.randint(5,15)/16,r_0=rng.uniform(.1,.9)*U,derived=dict(demand=demand,profit=dict(family='zero_marginal_cost_revenue',demand=demand)),metadata=dict(periods='All nonnegative integers',label_role='Parameter strata only. Infinite horizon in every tier.')),{}


PROBLEM = "P0499"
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
