"""Heavy-traffic parallel-server networks, both reduced-column cases, with local trees.
The padded arrays are an exact sparse encoding, not per-class clusters.
For each pool the first row/column index is 0. Edges are indexed locally
and can be sorted by consumption tree, class and processing tree on export.
"""
import numpy as np

def generate(seed, scale="large"):
    L={'small':9,'medium':4099,'large':1000003}[scale]
    rng=np.random.default_rng(seed)
    # Each non-cycle arc points to a higher-numbered parent. In Case II
    # only the last pool is idle. In Case I attach the last few to a cycle.
    loop=int(rng.integers(3,min(30,L-2))) if seed%2 else 0
    j=np.arange(L-1,dtype='i4')
    dest=np.empty(L,'i4')
    dest[:-1]=rng.integers(j+1,L,dtype='i4')
    dest[-1]=-1
    if loop:
        dest[-loop:-1]=np.arange(L-loop+1,L,dtype='i4')
        dest[-1]=L-loop
    # Two branches must merge. This excludes the previous single simple cycle.
    dest[0]=dest[1]=int(rng.integers(2,L))
    def draw(lo,hi,*shape):return rng.integers(lo,hi,(L,)+shape,dtype='i1')
    I=draw(2,6);K=draw(2,6)
    I[:3]=[2,4,3];K[:3]=[3,2,5]
    # A server j>0 attaches to an earlier class; class i>0 attaches
    # after server i (or the last server). Each new vertex is a leaf.
    parent_i=np.empty((L,4),'i1');parent_k=np.empty_like(parent_i)
    for j in range(1,5):
        parent_i[:,j-1]=rng.integers(0,np.minimum(I,j),dtype='i1')
        parent_k[:,j-1]=rng.integers(0,np.minimum(K,j+1),dtype='i1')
    parent_k[:,0]=1
    off=draw(-4,5,5);off[0,0]=-4
    arr=dict(classes=I,servers=K,server_parent=parent_i,class_parent=parent_k,
        destination=dest,external_server=rng.integers(0,K,dtype='i1'),
        external_class=rng.integers(0,I[np.maximum(dest,0)],dtype='i1'),
        class_workload8=draw(3,17,5),server_weight=draw(2,16,5),
        row_scale4=draw(2,12),holding_scale4=draw(2,13),premium16=draw(1,17,5),
        cheapest=rng.integers(0,I,dtype='i1'),allocation_weight=draw(1,21,9),
        internal_eff16=draw(4,16),external_eff16=draw(5,16),
        arrival_scv8=draw(2,14,5),service_scv8=draw(2,14,11),arrival_offset32=off)
    b=int(I.sum()+K.sum()-L)
    d=dict(problem='P0506',scale=scale,seed=seed,pools=L,classes=int(I.sum()),servers=int(K.sum()),
        basic=b,internal=L,external=L-int(loop==0),service_activities=b+2*L-int(loop==0),cycle_length=loop,
        case_section='I' if loop else 'II',discount=float(rng.uniform(.62,1.42)),
        control='Infinite-horizon reflected Brownian workload. Each pool has at most one external processing activity per Assumption 7.1.',
        renewal='r0=9/8. Arrival rates lambda*(1+arrival_offset32/(32*r)), service rates fixed. Independent standardized times 1/2 and 1+2v with probabilities 4v/(1+4v) and 1/(1+4v) for SCV v.',
        edges='For pool i use active slots of block(). Slot 0 root, 1..4 servers, 5..8 classes. Internal slot 9 serves class 1 at server 0. External slot 10 serves destination class from external_server, absent at the Case II root where server 0 is the idle column.')
    return d,arr

def block(a,start,stop):
    """Expand all physical, dual, and reduced coefficients for [start, stop)."""
    sl=slice(start,stop);i=a['classes'][sl];k=a['servers'][sl];n=len(i)
    row=np.arange(n)
    ci=np.zeros((n,9),'i1');si=np.zeros_like(ci)
    ci[:,1:5]=a['server_parent'][sl];si[:,1:5]=np.arange(1,5)
    ci[:,5:]=np.arange(1,5);si[:,5:]=a['class_parent'][sl]
    active=(ci<i[:,None])&(si<k[:,None])
    cls=np.arange(5)<i[:,None];srv=np.arange(5)<k[:,None]
    y=a['class_workload8'][sl]/8.
    z=a['server_weight'][sl]*srv
    z=z/z.sum(1,keepdims=True)
    c=a['row_scale4'][sl]/4.
    t=a['holding_scale4'][sl]/4.
    premium=a['premium16'][sl]/16.
    premium[row,a['cheapest'][sl]]=0
    h=t[:,None]*y*(1+premium)
    raw=active*a['allocation_weight'][sl]
    den=np.column_stack([(raw*(si==q)).sum(1) for q in range(5)])
    x=raw/np.maximum(1,den[row[:,None],si])
    rate=z[row[:,None],si]/y[row[:,None],ci]*active
    flow=x*rate
    service=flow*a['service_scv8'][sl,:9]/8
    lam=np.column_stack([(flow*(ci==q)).sum(1) for q in range(5)])
    variance=lam*a['arrival_scv8'][sl]/8+np.column_stack([(service*(ci==q)).sum(1) for q in range(5)])
    theta=lam*a['arrival_offset32'][sl]/32
    internal=z[:,0]/y[:,1]*a['internal_eff16'][sl]/16
    to=a['destination'][sl];u=np.maximum(0,to)
    ys=a['class_workload8'][u,a['external_class'][sl]]/8
    zs=z[row,a['external_server'][sl]]
    cross=np.where(to>=0,t*zs/(a['holding_scale4'][u]/4*ys)*a['external_eff16'][sl]/16,0.)
    diag=c*np.where(to>=0,zs,z[:,0])
    neg=-(a['row_scale4'][u]/4)*ys*cross
    M=c[:,None]*y*cls
    return dict(ci=ci,si=si,active=active,cls=cls,srv=srv,x=x,rate=rate,
        y=y*cls,z=z,lam=lam,theta=theta,h=h*cls,variance=variance,internal=internal,
        cross=cross,kappa=t/c,diagonal=diag,offdiag=neg,drift=(M*theta).sum(1),
        brownian_var=(M*M*variance).sum(1))


PROBLEM = "P0506"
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
