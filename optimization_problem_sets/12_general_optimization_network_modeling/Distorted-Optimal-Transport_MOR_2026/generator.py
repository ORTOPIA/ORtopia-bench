"""Example 2 has one fixed continuous model. Randomness only affects diagnostic couplings."""
from fractions import Fraction
import numpy as np

def generate(seed, scale="large"):
    n={'small':7,'medium':37,'large':137}[scale]
    rng=np.random.default_rng(seed)
    d=dict(problem='P0532',domain='all Borel couplings',marginals=[['uniform',0,1]]*2,
           cost='x+y',distortion={'cut':'1/2','polynomial_ascending':[[0,2,-2],[1,-2,2]]},
           objective='integral on [0,2] of h(Pr(X+Y>z)) dz',
           model_id='Example-2-fixed-uniform',case=scale,
           diagnostic_only='Continuous measure-preserving test maps. No grid or assignment restriction on the decision law.')
    # Rational thresholds for independent, exactly integrable x -> y maps.
    cuts=np.sort(rng.choice(49999,n,replace=False)+1)
    return d,dict(test_cut_numerator=cuts,test_denominator=np.array([100000]))

def h(t):
    return 2*t*(1-t) if t<=Fraction(1,2) else 1-2*t*(1-t)

def quantile_primitive(t):
    # U[0,1] + U[0,1] under the comonotone coupling.
    return t*t

def transport(x,cut):
    if not 0<=x<=1 or not 0<=cut<=.5:raise ValueError('map domain')
    return x if x<=cut else 1+cut-x

def survival(z,cut):
    if z<0:return 1
    if z<2*cut:return 1-z/2
    if z<1+cut:return 1-cut
    return 0

def exact_test_cost(cut):
    # Rational input produces a Fraction, no rounding or quadrature.
    return 1-cut+2*cut**2-Fraction(2,3)*cut**3


PROBLEM = "P0532"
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
