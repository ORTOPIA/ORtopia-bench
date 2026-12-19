import random


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    n, fan = {"small":(3,2), "medium":(7,4), "large":(15,7)}[scale]
    I = [f"i{k}" for k in range(n)]
    J = [f"j{k}" for k in range(max(2,n//2))]
    L = ["a","b"]
    def row(keys,lo,hi):
        return {k:r.uniform(lo,hi) for k in keys}
    def costs():
        return {i:row(J,.3,3.5) for i in I}
    root = "n0"
    C = {root:[f"n{k+1}" for k in range(fan)]}
    demand = {}
    for j, node in enumerate(C[root]):
        demand[node] = row(I,3.9,4.8)
        C[node] = [f"{node}_{k}" for k in range(r.randint(2,fan+1))]
        for leaf in C[node]:
            C[leaf] = []
            demand[leaf] = row(I,10,13) if j==0 else row(I,2,4.5) if j==1 else row(I,3,6)
    prob = {}
    for v,children in C.items():
        if children:
            weights = row(children,.7,1.3)
            if v==root:
                weights[children[0]] *= .35
            prob[v] = {k:x/sum(weights.values()) for k,x in weights.items()}
    rate = n/len(J)
    d = dict(r=root,I=I,J=J,L=L,C=C,bar_p=prob,d_ri=row(I,4,4.8),d_ni=demand,
             I_j=row(J,0,.2),C_j=row(J,4.9*rate,5.1*rate),g_j=row(J,.35,.75),
             q_rj=row(J,.2,1),q_nj={k:row(J,.2,1) for k in demand},f_rij=costs(),
             f_nij={k:costs() for k in demand},b_i=row(I,12,19))
    d["c_ℓ"] = row(L,4*n,6*n)
    d["K_jℓ"] = {j:row(L,1.6*rate,3.1*rate) for j in J}
    return d, {}


PROBLEM = "P0009"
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
