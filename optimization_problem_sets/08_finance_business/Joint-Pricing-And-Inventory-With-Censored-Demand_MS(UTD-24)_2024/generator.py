import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def base(tier,i):
    return {"periods":{"small":9,"medium":30,"large":115}[tier]+i*2,"stock_cap":6,
            "prices":[2,4,6],"continuous_price_interval":[1,7],"prior_type1":.35+.05*i,
            "high_probabilities":[0.4,0.5],"holding":.58+.05*i,"lost":1.7+.09*i,
            "belief_identifiability":"Likelihood ratios for high and low are 5/4 and 5/6. Unique prime factorization (3 and 5) makes the pair of informative counts uniquely recoverable from the odds.",
            "demand":"For price p, demand is 4-p/2 plus a nonnegative shock. The two discrete endpoints are 0 and 3. Its probability of being high depends on a fixed unobserved law.",
            "continuous_law":"In each fixed world, z has density (1+g*(2z/3-1))/3 on [0,3], g=6*(Pr(high)-0.5). In the original notation the mean curve is d(p)=4-p/2+3*Pr(high), and the centered noise is epsilon=z-3*Pr(high). The two-point quadrature preserves the mean."}


def generate(seed, scale="large"):
    j=slot(seed,scale)
    rng=np.random.default_rng(seed)
    d=base(scale,j)
    for k in ('prices','prior_type1','belief_identifiability'):d.pop(k)
    d.pop('high_probabilities')
    d.update(law_parameter_interval=[.34,.66],continuous_prior='uniform',demand='4-p/2+z, censored at available stock',continuous_law='Given q, density of z on [0,3] is (1+6*(q-.5)*(2*z/3-1))/3',holding=rng.uniform(.5,.9),lost=rng.uniform(1.7,2.5))
    return d,{}


def generate_oracle(secret_rng,d,a):
    q=secret_rng.uniform(*d['law_parameter_interval'])
    g=6*(q-.5)
    u=secret_rng.random(d['periods'])
    z=6*u/(1-g+np.sqrt((1-g)**2+4*g*u))
    return dict(q=np.array([q]),shock=z)


PROBLEM = "P0516"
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
