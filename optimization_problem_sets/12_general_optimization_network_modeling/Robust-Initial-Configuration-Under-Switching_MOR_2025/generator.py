"""Arbitrary switching with two noncommuting isometries. All data are rational.
Store a real state of dimension 2m as pairs of coordinates (or a complex m-vector).
The representation of the dense Householder operator uses O(m) entries.
"""
import numpy as np

def generate(seed, scale="large"):
    m={'small':64,'medium':4099,'large':500003}[scale]
    rng=np.random.default_rng(seed)
    a,b,c=[(3,4,5),(5,12,13),(8,15,17),(7,24,25),(20,21,29)][int(rng.integers(5))]
    v=rng.choice([-2,-1,1,2],m).astype('i1')
    v[rng.integers(m)]=1
    pairs=rng.permutation(m).astype('i4')
    rows=np.column_stack([pairs,np.roll(pairs,-1),np.roll(pairs,-2)])
    coeff=(rng.integers(43,68,(m,3))*rng.choice([-1,1],(m,3))).astype('i1')
    arrays=dict(reflector=v,indices=rows,weight100=coeff,
                budget100=rng.integers(82,121,m,dtype='i2'),
                cost1000=rng.integers(-1000,1001,(m,2),dtype='i2'))
    return dict(problem='P0542',dimension=2*m,seed=seed,scale=scale,
        rotation=[a,b,c],modes=['R z = ((a+i*b)/c) z','J z = conjugate(z) - 2*v*(v^T conjugate(z))/(v^T v)'],
        safety='Real and imaginary components have absolute value <=1. Each triple row has |real(sum(weight100*z))| and |imag(sum(weight100*z))| <= budget100.',
        objective='Minimize <cost1000, paired coordinates>/1000',horizon='all finite words including the empty word',
        representation='Complex notation for paired real variables only. No sign or integer restriction on x.',
        inequalities_in_P=8*m),arrays

def step(d,a,mode,z):
    p,q,r=d['rotation']
    if mode==0:return ((p+1j*q)/r)*z
    if mode!=1:raise ValueError(mode)
    v=a['reflector'].astype(float)
    y=z.conj()
    return y-2*v*((v@y)/(v@v))

def loads(a,z):
    return (a['weight100']*z[a['indices']]).sum(axis=1)/a['budget100']

def one_step_gauge(a,z):
    return max(float(np.abs(z.real).max()),float(np.abs(z.imag).max()),
               float(np.abs(loads(a,z).real).max()),float(np.abs(loads(a,z).imag).max()))

def all_words_gauge(d,a,z):
    # Exact infinite-word supremum, by the two orbit closures.
    return max(float(np.abs(w).max()) for y in (z,step(d,a,1,z)) for w in (y,loads(a,y)))


PROBLEM = "P0542"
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
