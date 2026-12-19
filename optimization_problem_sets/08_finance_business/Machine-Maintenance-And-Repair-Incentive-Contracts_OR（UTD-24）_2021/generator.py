import numpy as np
import math


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


CASES = {"small": [129, 143, 161], "medium": [10001, 10207, 10613, 11003],
         "large": [1000003, 1000133, 1000507]}


def make(paper, level, number, n):
    idx = {"small": 0, "medium": 3, "large": 7}[level] + number
    base = {"paper":paper,"id":f"{level}_{number:02}","grid_or_stage_count":n,
            "minimum_variables_and_rows":{"small":100,"medium":10000,"large":1000000}[level]}
    if paper==9:
        # n labelled operators; each adverse event resets the observable state to its
        # owner. Each owner can shirk under every possible last-event history.
        agents=math.ceil(math.sqrt(base["minimum_variables_and_rows"]))+number+2*idx
        base.update(n_agents=agents,rho=1,lambda_effort=1/agents,
                    lambda_shirk=1/agents+0.5,b=(1+idx/16)/2,
                    R_agent=(2+idx/8)*1.5,R_principal=10+idx/4,C=2+idx/8,
                    W_max=16,rotation_multiplier=7+idx,rotation_salt=13*idx)
        del base["grid_or_stage_count"]
    elif paper==14:
        base.update(r=1, rho=1, mu_low=(1+idx%3)/4, mu=2+idx%4,
                    beta=(8+idx)/8, R=(18+2*idx)/4)
        base["c"]=(base["mu"]-base["mu_low"])*base["beta"]
    elif paper==13:
        base.update(r=1,rho=2,mu=2*n,mu_low=n,b=1+idx/32,
                    c=1.5+idx/32,R=(16+idx)/n,K=(1+idx/32)/n,W_max=32,
                    cooldown_salt=idx*157)
    elif paper==12:
        base.update(r=1,mu_up=n,mu_up_shirk=2*n,mu_down=2*n,mu_down_shirk=n,
                    c_up=2+idx/16,c_down=1+idx/32,R=64+idx)
    return base


def generate(seed, scale="large"):
    j=slot(seed,scale)
    rng=np.random.default_rng(seed)
    d=make(12,scale,j+1,CASES[scale][j])
    u,v=rng.uniform(.7,3.1,2)
    d.update(mu_up=u,mu_down=v,mu_up_shirk=u+rng.uniform(.5,2.8),mu_down_shirk=v*rng.uniform(.15,.75),r=rng.uniform(.4,1.25),R=rng.uniform(60,105))
    return d,{}


PROBLEM = "P0511"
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
