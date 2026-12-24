"""Shared data loader for the frozen P0049 H001."""
import os
for var in ['OMP_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS','OPENBLAS_NUM_THREADS','BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[var]='1'
import sys, json, hashlib, itertools, time
sys.dont_write_bytecode=True
import numpy as np
from pathlib import Path
HOME=Path(__file__).resolve().parent
task=json.loads((HOME.parent/'tasks.json').read_bytes())['P0049-large']
src=Path(task['source'])
hashes=[hashlib.sha256((src/f).read_bytes()).hexdigest() for f in ('instance.json','data.npz')]
assert hashes==task['hashes']
d=json.loads((src/'instance.json').read_bytes())
a=dict(np.load(src/'data.npz',allow_pickle=False))
G=a['gates']
assert d['case']=='H001' and d['tradeoff']==.63 and d['logical']==30 and d['hardware']==36 and d['layers']==80
assert G.shape==(80,15,2) and np.all(np.sort(G.reshape(80,30))==np.arange(30))
assert set(a)=={'arcs','gates','ratio','site_noise','arc_noise','cross'}
assert set(map(tuple,a['arcs']))=={(i,j) for i in range(36) for j in range(36) if abs(i//6-j//6)+abs(i%6-j%6)==1}
assert len(a['arcs'])==120
U=np.array([i for i in range(36) if (i//6+i%6)%2==0])
V=np.array(sorted(set(range(36))-set(U)))
groups=[{tuple(sorted(pair)) for pair in layer} for layer in G]
repeats=np.array([len(A&B) for A,B in zip(groups,groups[1:])])
D=np.array([[abs(i//6-j//6)+abs(i%6-j%6) for i in range(36)] for j in range(36)])
def costs(holes):
    occ=np.ones(36);occ[list(holes)]=0
    p,q=a['cross'].T
    z=np.bincount(p,weights=np.maximum(a['ratio']-1,0)*a['site_noise'][q]*occ[q],minlength=120)
    C=np.full((36,36),np.inf)
    C[tuple(a['arcs'].T)]=.63*(a['arc_noise']+z)
    return .63*float(a['site_noise']@occ),C
def score(layout):
    holes=sorted(set(range(36))-set(layout[0]))
    assert layout.shape==(80,30) and layout.dtype.kind in 'iu'
    assert np.all(np.sort(layout)==sorted(set(range(36))-set(holes)))
    base,C=costs(holes)
    x=layout[np.arange(80)[:,None,None],G]
    arc=C[x[:,:,0],x[:,:,1]].sum()
    mv=int(D[layout[1:],layout[:-1]].sum())
    assert np.isfinite(arc)
    return dict(objective=80*base+arc+.37*mv,weighted_site_noise=80*base,weighted_arcs=arc,movement=mv,holes=holes)
