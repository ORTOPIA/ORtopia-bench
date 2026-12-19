"""P0069 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    x=s['on'].astype(float);y=s['start'].astype(float);z=s['stop'].astype(float)
    q=s['start_charge'];p=s['power'];r=s['headroom'];T=x.shape[1]
    prev=np.c_[a['initial'],x[:,:-1]];prevp=np.c_[a['initial_power'],p[:,:-1]]
    residual=[np.max(np.abs(y-z-x+prev)),np.max(-q),np.max(a['minimum'][:,None]*x-p),np.max(p-r),np.max(r-a['capacity'][:,None]*x),
              np.max(a['demand']-p.sum(axis=0)),np.max(a['demand']+a['reserve']-r.sum(axis=0)),
              np.max(p-prevp-a['ramp_up'][:,None]*prev-a['start_ramp'][:,None]*y),
              np.max(prevp-p-a['ramp_down'][:,None]*x-a['stop_ramp'][:,None]*z)]
    for delta,flags,rhs in [(a['up'],y,x),(a['down'],z,1-x)]:
        for length in np.unique(delta):
            ids=delta==length
            actual=np.lib.stride_tricks.sliding_window_view(flags[ids],length,axis=1).sum(axis=2)
            residual.append(np.max(actual-rhs[ids,length-1:]))
    prefix=np.c_[np.zeros(len(x)),x.cumsum(axis=1)]
    for lag in range(1,T):
        summed=prefix[:,lag:T]-prefix[:,:T-lag]
        residual.append(np.max(a['start_cost'][:,lag-1,None]*(x[:,lag:]-summed)-q[:,lag:]))
    value=np.sum(a['fixed'][:,None]*x+a['fuel'][:,None]*p+q)
    return dict(passed=bool(max(residual)<2e-5),objective=float(value),largest_residual=float(max(residual)))
