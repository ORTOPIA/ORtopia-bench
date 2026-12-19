import random
import numpy as np
from pathlib import Path


BASE=Path(__file__).resolve().parent


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def generate(seed, scale="large"):
    rng=random.Random(seed)
    j=slot(seed,scale)
    x,k={'small':(2+j,3),'medium':(35+4*j,5),'large':(1000000+101*j,8)}[scale]
    alpha=rng.choice([.25,.5,1.,2.])
    # Dyadic weights. The conditional means straddle the inventory rate.
    weights=[1/2**(k-1)]*k
    for _ in range(2**(k-1)-k):weights[rng.randrange(k)]+=1/2**(k-1)
    shape=rng.sample(range(2,18),k)
    rate=[2.**(round(np.log2(aa/(x*alpha)))+rng.randint(-2,2)) for aa in shape]
    mu=sum(w*a/b for w,a,b in zip(weights,shape,rate))
    var=sum(w*(a/b**2+(a/b-mu)**2) for w,a,b in zip(weights,shape,rate))
    law=dict(family='gamma_mixture_rate',a_0=shape,b_0=rate,w_0=weights)
    res=dict(family='exponential',r=rng.choice([.5,1,2,4]))
    import hashlib
    return dict(instance_id=f'{scale}_{j+1:02d}',x_0=x,alpha=alpha,K=k,a_0=shape,b_0=rate,w_0=weights,F=res,derived=dict(reservation_functions=res,arrival_rate_law=law,mu_0=mu,lambda_variance=var),metadata=dict(tier=scale,mathematical_model_sha256=hashlib.sha256((BASE/'mathematical_model.tex').read_bytes()).hexdigest(),input_bookkeeping_metric=(x+1)*(1+3*k),prior_scope='Distinct Gamma components, rate convention.')),{}


PROBLEM = "P0491"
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
