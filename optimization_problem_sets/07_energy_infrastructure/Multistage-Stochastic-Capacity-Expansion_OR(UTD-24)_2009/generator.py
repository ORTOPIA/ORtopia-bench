import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def generate(seed, scale="large"):
    rng=np.random.default_rng(seed)
    T={'small':5,'medium':12,'large':18}[scale]
    levels=[]
    for t in range(T):
        n=2**t
        d=np.ones((1,2),int)*3 if not t else np.repeat(d,2,axis=0)
        d=np.maximum(1,d+rng.integers(-1,4,(n,2)))
        U=rng.integers(1,6,(n,2))
        C=rng.integers(1,16,(n,2,2))
        C[:,0,0]=rng.integers(1,6,n)
        C[:,1,1]=rng.integers(1,6,n)
        C[:,1,0]+=3
        C[:,0,1]+=3
        levels.append(dict(demand=d.tolist(),unit_capacity=U.tolist(),delay=rng.integers(0,2,(n,2)).tolist() if 0<t<T-1 else [[0,0]]*n,life=rng.integers(2,7,(n,2)).tolist(),productive_cost=C.tolist(),fallback_cost=rng.integers(4,14,(n,2)).tolist(),expansion_cost=rng.integers(1,24,(n,2)).tolist()))
    nodes=2**T-1
    cols=sum(2**(t-1)*4**t for t in range(1,T+1))
    links=sum(2*t*2**(t-1) for t in range(1,T+1))
    return dict(schema='multi-facility-MP-v2',size=scale,instance_id=f'{scale}_{slot(seed,scale)+1:02}',seed=seed,stages=T,facilities=2,initial_capacity=[0,0],levels=levels,tree='Equiprobable binary heap, levels in heap order.',columns='Two request bits per ancestor, root first. Capacity at descendant n from grant at h is unit_capacity[h,f] if delay[h,f] <= depth(n)-depth(h) < delay[h,f]+life[h,f], otherwise zero. All words feasible via fallback.',operating_set='Minimize productive_cost[f,j] * flow[f,j] plus fallback_cost[j] * fallback[j], summed over indices. Nonnegative flows satisfy both demands exactly, each facility total bounded by its requested capacity. Expansion cost charged once at grant.',scale_basis="Compact after eliminating dominated request words. Four flow constraints and eight variables per node.",size_counts=dict(compact_variables=8*nodes,compact_rows=4*nodes,grants=2*nodes,selectors=cols,binary_variables=cols+2*nodes,ancestor_link_rows=links,selection_rows=nodes,structural_constraints=links+nodes)),{}


PROBLEM = "P0520"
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
