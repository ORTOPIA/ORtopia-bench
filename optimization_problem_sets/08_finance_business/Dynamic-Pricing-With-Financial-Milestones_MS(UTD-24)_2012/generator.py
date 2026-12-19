"""Generate nonlinear power-law demand with sales and revenue milestones."""

import random


def generate(seed,scale="large"):
    rng=random.Random(seed)
    m,C={'small':(4,8),'medium':(6,14),'large':(10,48)}[scale]
    T,L,P=rng.choice([128,256,512]),rng.choice([2,4,8]),rng.choice([4,8,16])
    times=sorted(rng.sample(range(2,31),m-1))+[32]
    tau=[T*j/32 for j in times]
    def target(maximum):
        w=[rng.randint(1,9) for _ in tau]
        return [0]+[maximum*sum(w[:i])/sum(w) for i in range(1,m+1)]
    # F(p) = (p/P)^a. The inverse demand revenue is concave for a>0.
    exponent=rng.choice([2,3])
    xi=target(C*rng.uniform(.6,.95))
    zeta=target(P*C*rng.uniform(.45,.74))
    return dict(C=C,T=T,Lambda=L,p_bar=P,F=dict(family="power",exponent=exponent,
                definition="F(p)=(p/p_bar)^exponent on [0,p_bar]"),
                sales_target_times=tau,revenue_target_times=tau,xi=xi,zeta=zeta,
                beta_1=[rng.randint(1,20) for _ in tau],beta_2=[rng.randint(1,20) for _ in tau],
                sigma=.25,K_lower=.01,K_upper=1,kappa_lower=.01),{}


PROBLEM = "P0486"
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
