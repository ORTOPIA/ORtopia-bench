"""Full law and on-demand policy replay for the continuous-time matching process."""
from __future__ import annotations
import importlib.util
from pathlib import Path
import numpy as np

PROBLEM="P0019"
EXTENSION=False
SCOPE="All nonanticipating matching rules on [0,T]. No path tree, branching restriction, arrival cap or clock discretization."
DIFFERENCE="Known piecewise-constant rate functions, independent marked Poisson primitives and heterogeneous continuous patience distributions."
RETIRED_OPTIONS={}

def _draw(rng,small,medium=False):
    n,j,h=(3,4,7) if small else (6,10,20) if medium else (12,24,64)
    windows=rng.uniform(.7,1.65,h)
    edges=np.r_[0.,np.cumsum(windows)]
    # Rates apply to calendar intervals, independent of the passenger count.
    trend=rng.uniform(.55,1.45,(h,1))
    supply=rng.uniform(.55,2.8,(h,n))*trend
    riders=rng.uniform(.4,2.25,(h,j))*trend*n/j
    rates=rng.uniform(.06,.42,(h,n))
    initial=rng.uniform(.9,2.2,n)
    pickup=rng.uniform(.55,6.8,(h,j,n))
    benefit=rng.uniform(1.,10.,(j,n))
    patience=rng.uniform(1.4,5.3,(h,j))
    return dict(horizon=float(edges[-1]),blocks=h,driver_classes=n,rider_classes=j,
                initial_law="Independent Poisson counts with initial_mean.",
                patience_law="Independent unit exponential mark for each passenger. At period m multiply by patience_mean[m,j].",
                event_law="Piecewise constant on [edge[m],edge[m+1]); extend final values beyond T. Separate independent unit-rate Poisson drivers per primitive.",
                action="At each passenger arrival return 0 to reject or 1..N for an available driver. Passenger indices in callback are zero-based."),dict(
                edge=edges,arrival_rate=supply,passenger_rate=riders,theta=rates,initial_mean=initial,
                pickup=pickup,weights=benefit,patience_mean=patience)

def structure(d,a):
    n,j,h=d['driver_classes'],d['rider_classes'],d['blocks']
    return dict(positive=np.all([np.min(a[k])>0 for k in ('arrival_rate','passenger_rate','theta','patience_mean','initial_mean')]),
        timing=a['edge'][0]==0 and np.all(np.diff(a['edge'])>0) and a['edge'][-1]==d['horizon'],
        shape=a['pickup'].shape==(h,j,n) and a['weights'].shape==(j,n),
        rival_preference=np.unique(a['weights'].argmax(axis=1)).size>1)

def generate_oracle(rng,d,a):
    return dict(entropy=rng.integers(0,2**32,8,dtype=np.uint32))

def replay(d,a,entropy,replicate,policy):
    """Generate one fresh path for any replicate >=0. Same key recouples all
    primitives under competing policies, including the time-changed departures.
    The policy sees a read-only prefix of past events and current pre-match queue.
    A past passenger record contains its mark after the decision, never before.
    """
    n,j=d['driver_classes'],d['rider_classes']
    key=np.random.SeedSequence(list(map(int,entropy)),spawn_key=(int(replicate),))
    rs=[np.random.default_rng(k) for k in key.spawn(2*n+2*j+1)]
    initial=rs[-1].poisson(a['initial_mean'])
    q=initial.copy()
    count=np.zeros(2*n+j,dtype=np.int64)
    matches=np.zeros((j,n),dtype=np.int64)
    gap=np.array([g.exponential() for g in rs[:2*n+j]])
    history=[]
    for m,start in enumerate(a['edge'][:-1]):
        t=start
        stop=a['edge'][m+1]
        r=np.r_[a['arrival_rate'][m],a['passenger_rate'][m],np.zeros(n)]
        while t<stop:
            r[n+j:]=a['theta'][m]*q
            dt=np.divide(gap,r,out=np.full_like(gap,np.inf),where=r>0)
            k=int(dt.argmin())
            if dt[k]>=stop-t:
                gap=np.maximum(0.,gap-r*(stop-t))
                break
            t+=dt[k]
            gap=np.maximum(0.,gap-r*dt[k])
            gap[k]=rs[k].exponential()
            count[k]+=1
            if k<n:
                q[k]+=1
                history.append((float(t),"arrival",k))
            elif k>=n+j:
                i=k-n-j
                q[i]-=1
                history.append((float(t),"departure",i))
            else:
                b=k-n
                action=policy(float(t),m,b,tuple(map(int,q)),tuple(history))
                if not isinstance(action,(int,np.integer)) or not 0<=action<=n or (action and q[action-1]==0):
                    raise ValueError("Infeasible recommendation")
                mark=rs[2*n+j+b].exponential()
                accepted=bool(action and mark*a['patience_mean'][m,b]>=a['pickup'][m,b,action-1])
                if accepted:
                    matches[b,action-1]+=1
                    q[action-1]-=1
                history.append((float(t),"passenger",b,int(action),float(mark),accepted))
            if np.any(q<0):raise ArithmeticError("negative queue")
    if not np.array_equal(q,initial+count[:n]-count[n+j:]-matches.sum(axis=0)):
        raise ArithmeticError("queue balance")
    return dict(history=history,initial=initial,final=q,drivers=count[:n],passengers=count[n:n+j],
                departures=count[n+j:],matches=matches,reward=float(np.sum(a['weights']*matches)))

def _shared():
    path=Path(__file__).resolve().parents[3]/"tools/generators/structured.py"
    spec=importlib.util.spec_from_file_location("structured",path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def _model():
    from types import SimpleNamespace
    return SimpleNamespace(**globals())

def generate(seed,scale="large",*,size=None):
    return _shared().generate(_model(),seed,scale,size=size)

if __name__=="__main__":_shared().main(_model())
