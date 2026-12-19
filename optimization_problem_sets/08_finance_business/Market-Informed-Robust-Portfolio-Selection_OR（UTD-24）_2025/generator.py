import random, math


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    n,m={"small":(18,6),"medium":(96,25),"large":(768,160)}[scale]
    dx=3
    eps=.25
    x0=[r.uniform(-.1,.1) for _ in range(dx)]
    x=[[r.uniform(-.18,.18) for j in x0] for i in range(n)]
    y=[[r.uniform(-.14,.19)+.01*math.sin(i+j) for j in range(m)] for i in range(n)]

    dist=[sum((v-w)**2 for v,w in zip(x0,row)) for row in x]
    return dict(sample_size=n,asset_count=m,side_information_dimension=dx,outcome_dimension=m,
                query_side_information=x0,sample_side_information=x,sample_outcomes=y,
                tradable=[True]*(m-1)+[False],rho=eps*max(dist)+r.uniform(.02,.05),epsilon=eps,eta=.08), {}


PROBLEM = "P0074"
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
