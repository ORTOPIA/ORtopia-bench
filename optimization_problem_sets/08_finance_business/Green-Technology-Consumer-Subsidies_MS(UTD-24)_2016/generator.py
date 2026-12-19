"""Positive nonlinear additive demand, with a separate one-market target and geographic extension."""
import numpy as np

PROBLEM="P0473"
EXTENSION=True
SCOPE="Overlapping expected adoption quotas"
DIFFERENCE=("The single-market problem is instantiated independently at every index using target. "
            "The geographic extension uses the same suppliers and the separate quota rows. "
            "Theorem 1 condition (9) is certified on an endogenous interval containing all best replies. "
            "No exogenous price or subsidy cap is imposed.")
RETIRED_OPTIONS={}

def _draw(rng,smoke,medium=False):
    n=17 if smoke else 4099 if medium else 1_000_003
    link=(np.arange(n)+rng.integers(2,n//2,n))%n
    A=rng.uniform(85,115,n)
    b=rng.uniform(.060,.095,n)
    a=dict(quota_neighbor=link.astype("i4"),nominal_at_cost=A,
           decay_1=b,decay_2=b*rng.uniform(1.05,1.19,n),weight=rng.uniform(.18,.82,n),
           unit_cost=rng.integers(6,12,n,dtype="u1"),
           shock_linear=rng.integers(8,25,n,dtype="u1"),
           shock_quadratic=rng.integers(4,13,n,dtype="u1"),
           shock_cubic=rng.integers(3,12,n,dtype="u1"),
           target=A*rng.uniform(1.07,1.4,n),
           quota=(A+A[link])*rng.uniform(1.08,1.34,n))
    return dict(markets=n,subsidy_decisions=n,coverage_rows=n,noise_scale=32,
        single_market="At any index, equations (1) and (2) use this supplier's target independently. The quota arrays are unused in this version.",
        demand="A=nominal_at_cost, c=unit_cost. y(z)=A*(weight*exp(-decay_1*(z-c))+(1-weight)*exp(-decay_2*(z-c))).",
        noise="For U uniform on [0,1], epsilon=sum_{j=1}^3 s_j*(U^j-1/(j+1))/noise_scale, s=(shock_linear,shock_quadratic,shock_cubic). No truncation.",
        objective="For nonnegative subsidies anticipate each supplier's profit-maximizing price and stock. Minimize total expected subsidy expenditure.",
        coverage="In the geographic extension row i requires expected sales at i and quota_neighbor[i] to sum to at least quota[i].",
        curvature_scope="For every r>=0, (9) on c<=p<=c+1/decay_1. Beyond this interval the reduced profit derivative is strictly negative for all r>=0."),a

def structure(d,a):
    n=d["markets"]
    A=a["nominal_at_cost"]
    j=a["quota_neighbor"]
    return dict(indexed=n==len(j)==len(A)==d["subsidy_decisions"]==d["coverage_rows"],
                market_targets=np.all(A<a["target"]),
                nonlinear=np.all((a["decay_2"]>a["decay_1"])&(a["decay_1"]>0)),
                independent_quota_map=np.ptp((j-np.arange(n))%n)>0,
                geographic_pressure=np.all(a["quota"]>A+A[j]))

def one_market(d,a,index):
    """Return only the paper's one-supplier data, excluding geographic coverage data."""
    return {**{k:v[index].item() for k,v in a.items() if k not in ("quota_neighbor","quota")},
            **{k:d[k] for k in ("demand","noise","noise_scale","curvature_scope")}}

def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())


