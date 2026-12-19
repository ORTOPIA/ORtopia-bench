"""P0202 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n,B,H,W=(d[k] for k in ('ships','berths','horizon','scenarios'))
    w,i,p,t=(s[key] for key in ('step','ship','profile','time'))
    if (not len(w)==len(i)==len(p)==len(t)==(W+1)*n or any(z.ndim!=1 or not np.issubdtype(z.dtype,np.integer) for z in (w,i,p,t))
            or np.any((w<0)|(w>W)) or np.any((i<0)|(i>=n)) or np.any((p<0)|(p>=2))
            or np.unique(w*n+i).size!=len(w) or any(not np.isfinite(z).all() for z in s.values())):
        return dict(passed=False,objective=0.)
    berth,yard,early,late,delay,pi,tau,share=(s[key] for key in ('berth','yard','early','late','delay','indicator','tau','share'))
    if berth.shape!=(n,B) or any(z.shape!=(n,) for z in (yard,early,late)) or any(z.shape!=(W,n) for z in (delay,pi,tau,share)):
        return dict(passed=False,objective=0.)
    peak=float(np.max(s['integer_error']))
    def le(z):
        nonlocal peak
        peak=max(peak,float(np.max(z,initial=0.)))
    for z in (berth,yard,pi):
        le(abs(z-np.rint(z)));le(-z)
    for z in (berth,pi): le(z-1)
    le(abs(berth.sum(axis=1)-1))
    le(a['yard_min']-yard)
    le(yard.sum()-d['yard'])
    for z in (early,late,delay,tau,share): le(-z)
    begins=np.zeros((W+1,n),dtype=int)
    ends=np.zeros_like(begins)
    begins[w,i]=t
    ends[w,i]=t+a['h'][i,p]-1
    le(np.vstack((a['af'],a['release']))-begins)
    le(ends-H)
    le(ends[0]-a['bf'])
    if t.min()<1 or ends.max()>H:
        return dict(passed=False,objective=0.,reason='service outside horizon')
    occupancy=np.zeros((W+1,B,H),dtype=np.int16)
    levels=np.zeros((2,W+1,H),dtype=np.int16)
    bindex=np.argmax(berth,axis=1)
    for step,ship,prof,time in zip(w,i,p,t):
        dur=a['h'][ship,prof]
        window=slice(time-1,time-1+dur)
        occupancy[step,bindex[ship],window]+=1
        levels[0,step,window]+=a['upper'][ship,prof,:dur]
        levels[1,step,window]+=a['lower'][ship,prof,:dur]
    le(occupancy-1)
    le(levels.sum(axis=0)-np.minimum(a['cap'],d['crane_limit']))
    le(abs(levels[0]-levels[1])-d['floor_gap'])
    le(a['ae']-begins[0]-early)
    le(ends[0]-a['be']-late)
    le(ends[1:]-ends[0]-delay)
    z=d['block_size']
    delta=a['load']-z*yard
    le(delta*(1-pi))
    le(-delta*pi)
    le(abs(tau-pi*yard))
    le(delta/z-share)
    le(share-delta/z-1)
    le(yard.sum()+share.sum(axis=1)-d['yard'])
    handling=d['loaded_dedicated']*a['load']+(d['loaded_shared']-d['loaded_dedicated'])*(a['load']*pi-z*tau)
    scenario=(delay*a['delay']+handling+d['unload']*a['unload']+d['shared']*share).sum(axis=1)
    value=a['plan']@(early+late)+d['dedicated']*yard.sum()+a['prob']@scenario
    return dict(passed=bool(peak<=1e-5),objective=float(value),max_violation=peak)
