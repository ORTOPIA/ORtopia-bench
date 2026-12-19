"""P0179 registered large-instance feasibility checks."""

import numpy as np

def baseline(a):
    from math import fsum
    t=a['origin_type'];ii=np.arange(len(t));v=a['original_speed'][ii,t];c=a['coeff'][ii,t]
    return fsum(a['distance']*(c[:,0]*v*v+c[:,1]*v+c[:,2]/v**2+c[:,3]/v**3))

def indices(d):
    T=d['groups']*d['tails_per_group'];L=(d['stages']+1)*T
    return T,L,np.minimum(np.arange(L)//T+1,d['stages'])*T+np.arange(L)%T

def verify(d,stored,s):
    a=dict(stored) if hasattr(stored,'files') else stored
    T,L,nxt=indices(d);F=d['fleet_types'];ix=np.arange(L);typ=s['assigned'];v=s['velocity'];delay=s['dep_delay'];chosen=s['swaps']
    if (typ.shape!=(L,) or v.shape!=(L,F) or delay.shape!=(L,F) or
          any(not np.issubdtype(x.dtype,np.integer) for x in (typ,chosen)) or np.any((typ<0)|(typ>=F)) or
          len(set(chosen.tolist()))!=len(chosen) or np.any((chosen<0)|(chosen>=len(a['left']))) or
          not all(np.isfinite(x).all() for x in s.values())):return dict(passed=False,objective=0.)
    peak=float(max(s['integer_error']))
    def bad(x):
        nonlocal peak
        peak=max(peak,float(np.max(x,initial=0.)))
    selected=(np.arange(F)[None,:]==typ[:,None]);orig=a['origin_type'];bad(typ[:T]!=orig[:T])
    bad(a['seats'][typ]-a['passengers'])
    bad(-delay);bad(delay-selected*a['delay_cap'][:,None]);bad(selected*a['original_speed']-v);bad(v-selected*a['upper_speed'])
    speed=v[ix,typ]
    if np.any(speed<=0):return dict(passed=False,objective=0.)
    elapsed=np.zeros_like(v);elapsed[ix,typ]=a['distance']/speed
    s1=a['left'];s2=a['right'];counts=np.bincount(np.r_[s1[chosen],s2[chosen]],minlength=L)
    bad(counts-1);bad(counts.reshape(-1,T).sum(axis=0)-1);bad((typ!=typ[nxt]).astype(int)-counts)
    bad(typ[nxt[s1[chosen]]]!=orig[s2[chosen]]);bad(typ[nxt[s2[chosen]]]!=orig[s1[chosen]])
    depart=a['depart'];arr=a['scheduled'];nc=a['noncruise'];turn=a['turnaround'];cap=a['delay_cap']
    for l,k in ((ix,ix),(s1,s2),(s2,s1)):
        f=orig[k];n=nxt[l];LHS=depart[n]*selected[n,f]+delay[n,f]+(arr[k]+cap[k]+turn[k])*(~selected[n,f])
        RHS=(depart[k]+turn[k]+nc[k,f])*selected[k,f]+delay[k,f]+elapsed[k,f];bad(RHS-LHS)
    l,f=np.nonzero(np.arange(F)[None,:]!=orig[:,None]);n=nxt[l]
    bad((depart[l]+turn[l]+nc[l,f])*selected[l,f]+delay[l,f]+elapsed[l,f]-depart[n]*selected[n,f]-delay[n,f])
    c=a['coeff'][ix,typ];fuel=np.sum(a['distance']*(c[:,0]*speed**2+c[:,1]*speed+c[:,2]/speed**2+c[:,3]/speed**3))
    base=baseline(a);bad(d['carbon_factor']*(fuel-base-base*d['allowed_increment_fraction']))
    late=np.maximum(0.,depart-arr+delay[ix,typ]+elapsed[ix,typ]+nc[ix,typ])
    value=a['delay_weight']@late+(d['fuel_price']+d['carbon_price']*d['carbon_factor'])*(fuel-base)+a['swap_cost'][chosen].sum()
    return dict(passed=bool(peak<2e-5),objective=float(value),max_violation=peak)
