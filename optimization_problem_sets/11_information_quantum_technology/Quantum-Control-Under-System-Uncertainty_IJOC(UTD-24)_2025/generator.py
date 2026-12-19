import random


def encode(a):return [[{'real':float(z.real),'imag':float(z.imag)} for z in row] for row in a]


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    import numpy as np
    n, J, T, S = {"small":(3,3,8,5),"medium":(4,4,20,11),"large":(6,6,64,30)}[scale]
    rng=np.random.default_rng(r.getrandbits(63))
    def random_matrix():
        return rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))
    def hamiltonian():
        h=random_matrix()
        h=h+h.conj().T
        return encode(h/np.linalg.norm(h,ord=2))
    def noise():
        return rng.uniform(-.18,.18,(S,T)).tolist()
    q,R=np.linalg.qr(random_matrix())
    phase=R.diagonal()/abs(R.diagonal())
    d=dict(T=T,Delta_t=r.uniform(2,3)/T,alpha=.55,eta=.43,theta=r.uniform(.025,.12),
           p=rng.dirichlet(np.full(S,3.)).tolist(),xi_0=noise(),xi={str(i+1):noise() for i in range(J)},
           X_init=encode(np.eye(n)),X_targ=encode(q*phase),completion_seed=r.randrange(10000000))
    d["H^(0)"]=hamiltonian()
    d["H^(j)"]={str(i+1):hamiltonian() for i in range(J)}
    return d, {}


PROBLEM = "P0056"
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
