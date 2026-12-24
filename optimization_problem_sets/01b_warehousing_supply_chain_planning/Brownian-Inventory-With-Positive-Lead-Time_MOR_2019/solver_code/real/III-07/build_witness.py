"""Find a rational piecewise linear derivative for a global diffusion lower bound."""
from fractions import Fraction
from pathlib import Path
import json
import math
import statistics

HERE = Path(__file__).resolve().parent
def input_file(name):
    return next(p for p in (HERE/name, HERE.parent/name) if p.is_file())

def construct():
    case = json.loads(input_file("case.json").read_bytes())
    sample = [Fraction(v) for _, v in case["selected_days"]]
    drift = float(statistics.mean(sample))
    variance = float(statistics.pvariance(sample))
    gamma = float(Fraction(case["discount_per_day"]))
    sigma = math.sqrt(variance)
    factor = gamma*math.exp(gamma)
    grid, cells, scale = 2048, 1536, 10**12
    loss = []
    for i in range(cells+1):
        x = i/grid
        z = x/sigma
        # E[h(x + sigma Z)] + kappa*x
        loss.append((1+factor)*x + 4*(sigma*math.exp(-z*z/2)/math.sqrt(2*math.pi) - x*math.erfc(z/math.sqrt(2))/2))
    def design(level):
        p = [0]
        # At each endpoint the diffusion contributes variance*grid*(pR-pL)/2.
        coefficient = variance*grid/2
        for i in range(cells):
            current = p[-1]/scale
            left = (level + gamma*i/grid + drift*current - loss[i] + .000023)/coefficient
            right = (level + gamma*(i+1)/grid + drift*current - loss[i+1] + .000023)/(coefficient-drift)
            following = p[-1] + math.ceil(scale*max(0,left,right))
            if following > scale:
                return None
            p.append(following)
        return p
    lo, hi = 250000, 280000
    assert design(lo/10**6) and design(hi/10**6) is None
    while hi-lo>1:
        mid=(hi+lo)//2
        if design(mid/10**6):
            lo=mid
        else:
            hi=mid
    level = Fraction(lo,10**6)
    witness = dict(level=str(level),grid_denominator=grid,derivative_denominator=scale,derivative_numerators=design(float(level)))
    return witness

if __name__ == "__main__":
    result = construct()
    print(json.dumps(result,separators=(",",":")))
