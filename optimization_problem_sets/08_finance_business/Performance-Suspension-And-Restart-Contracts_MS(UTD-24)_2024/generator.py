"""Generate unrestricted public-history contract parameters and a nonbinding promise bound."""

from fractions import Fraction as F
import random


def generate(seed, scale="large"):
    rng=random.Random(seed)
    i=seed%(4 if scale=="medium" else 3)
    # Exact dyadics keep IC and Assumption 1 independently checkable after JSON.
    def pick(start,stop): return F(rng.randint(start,stop),64)
    r=pick(24,86)
    rho=r+pick(6,86)
    b=pick(35,95)
    c=b+pick(4,65)
    low=pick(5,177)
    mu=low+pick(50,174)
    K=pick(6,105)
    beta=b/(mu-low)
    M=mu*beta/rho
    # Positive employment is strictly preferable to permanent suspension
    # for at least one admissible policy. No optimal policy is stipulated.
    for _ in range(256):
        R=pick(180,1280)
        if R*(mu-low)>c+mu*beta+r*K: break
    else: raise ValueError("Insufficient employment premium")
    cap=int(M)+1+rng.randint(1,6)
    data=dict(paper=13,id=f"{scale}_{i+1:02}",r=float(r),rho=float(rho),b=float(b),
              c=float(c),R=float(R),mu_low=float(low),mu=float(mu),K=float(K),W_max=cap,
              horizon="infinite",restart="Unrestricted public-history switches D and integrable predictable intensity q under (1). Charge K at every start.",
              diagnostic_events={"small":129,"medium":10001,"large":1000003}[scale]+17*i,
              diagnostic_scope="Sampling budget only. Not a finite-state or finite-date optimization.",
              promise_certificate=dict(beta=str(beta),dominating_barrier=str(M),
                  theorem="Post-payment promises can be capped at M=mu*beta/rho while preserving switching and compliance. No strictly binding W_max is needed."))
    return data,{}


PROBLEM = "P0512"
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
