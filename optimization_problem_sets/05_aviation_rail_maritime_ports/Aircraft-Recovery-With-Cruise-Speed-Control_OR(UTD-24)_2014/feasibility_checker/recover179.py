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
    T,L,nxt=indices(d);F=d['fleet_types'];ix=np.arange(L)
    invalid = dict(passed=False,objective=0.)
    required = {'assigned':(L,), 'velocity':(L,F), 'dep_delay':(L,F)}
    optional = {'integer_error':(1,), 'spill':(L,), 'cruise_time':(L,F),
                'prescribed_delay':(L,)}
    if any(name not in s or s[name].shape!=shape for name,shape in required.items()):
        return invalid
    if any(name in s and s[name].shape!=shape for name,shape in optional.items()):
        return invalid
    if any(x.dtype.kind not in "iuf" or not np.isfinite(x).all() for x in s.values()):
        return invalid
    typ=s['assigned'];chosen=s.get('swaps')
    if (typ.dtype.kind not in 'iu' or np.any((typ<0)|(typ>=F))
          or chosen is None or chosen.ndim!=1 or (chosen.size and chosen.dtype.kind not in 'iu')
          or np.any((chosen<0)|(chosen>=len(a['left']))) or len(np.unique(chosen))!=chosen.size):
        return invalid
    typ=typ.astype(np.intp,copy=False);chosen=chosen.astype(np.intp,copy=False)
    v=s['velocity'].astype(float,copy=False);delay=s['dep_delay'].astype(float,copy=False)
    spill=s['spill'].astype(float,copy=False) if 'spill' in s else np.zeros(L)
    peak=float(s['integer_error'][0]) if 'integer_error' in s else 0.
    if peak<0:return invalid
    def bad(x):
        nonlocal peak
        peak=max(peak,float(np.max(x,initial=0.)))
    selected=(np.arange(F)[None,:]==typ[:,None]);orig=a['origin_type'];bad(typ[:T]!=orig[:T])
    # The prescribed scalar is independent of each fleet-indexed departure delay.
    if 'prescribed_delay' in s:
        bad(np.abs(s['prescribed_delay'].astype(float)-a['prescribed']))
    bad(-spill);bad(spill+a['seats'][typ]-a['passengers'])
    bad(-delay);bad(delay-selected*a['delay_cap'][:,None]);bad(selected*a['original_speed']-v);bad(v-selected*a['upper_speed'])
    speed=v[ix,typ]
    if np.any(speed<=0):return dict(passed=False,objective=0.)
    # v*t = distance*z leaves unassigned times free, subject to the same
    # turnaround and arrival constraints. The compact legacy form selects zero.
    if 'cruise_time' in s:
        elapsed=s['cruise_time'].astype(float,copy=False)
        bad(-elapsed)
        bad(np.abs(v*elapsed-a['distance'][:,None]*selected))
    else:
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
    late=np.maximum(0.,depart-arr+delay.sum(axis=1)+elapsed.sum(axis=1)+nc[ix,typ])
    value=a['delay_weight']@late+(d['fuel_price']+d['carbon_price']*d['carbon_factor'])*(fuel-base)+a['swap_cost'][chosen].sum()+a['spill_cost']@spill
    return dict(passed=bool(peak<2e-5 and np.isfinite(value)),objective=float(value),max_violation=peak)
