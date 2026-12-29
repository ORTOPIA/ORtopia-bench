"""P0183 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n,T=d['suppliers'],d['days'];h=T//2
    # Check every coordinate before arithmetic to prevent NumPy broadcasting
    # one supplier, day or tariff band into other decisions.
    shapes = {'mode':(n,3),'p':(n,T,3),'q':(n,T,3),'single':(n,),
              'freq':(n,len(a['frequency'])),'tick':(n,T),'stock':(n,T+1),
              'trucks':(n,T,2),'zone_trucks':(T,d['zones'])}
    for name in ('loaded','empty','ces'):
        bands=len(a['ces_lo']) if name=='ces' else a['ltl_lo'].shape[1]
        for suffix in ('_i','_w'):
            shapes[name+suffix]=(n,T,bands)
    if any(k not in s or s[k].shape!=shape or s[k].dtype.kind not in 'biuf'
           or not np.isfinite(s[k]).all() for k,shape in shapes.items()):
        return dict(passed=False,objective=0.)
    s={k:s[k].astype(float,copy=False) for k in shapes}
    mode,p,q,one,freq,tick,stock,tr,zt=(s[k] for k in ('mode','p','q','single','freq','tick','stock','trucks','zone_trucks'))
    peak=0.
    def le(value):
        nonlocal peak
        peak=max(peak,float(np.max(value,initial=0.)))
    def eq(value):
        le(abs(value))
    for key,val in s.items():
        le(-val)
        if key in ('mode','p','single','freq','tick','trucks','zone_trucks') or key.endswith('_i'):
            eq(val-np.rint(val))
            if key not in ('trucks','zone_trucks'):le(val-1)
    eq(q.sum(axis=(1,2))-1);eq(mode.sum(1)-1);le(p.sum(axis=(1,2))-1-T*(1-one))
    le(q[:,:h,2].sum(1)-q[:,h:,2].sum(1)-one);eq(tick.sum(1)-freq@a['frequency']);eq(freq.sum(1)-1)
    for part in (p[:,:h],p[:,h:]):le(1-one-part.sum(axis=(1,2)))
    le(mode-p.sum(1));daily=q.sum(2)
    le(np.arange(1,T+1)/T-stock[:,0:1]-np.cumsum(daily,axis=1))
    exp=daily-1/T;exp[:,0]+=a['safety'];eq(np.diff(stock,axis=1)-exp)
    le(p.sum(2)-1);le(tick/T-daily);le(q-p);le(p-mode[:,None,:])
    vol=a['volume']; mass=vol*a['density']; ec=vol*a['packing']*a['empty_density']
    le(d['min_load']/vol[:,None,None]*p[:,:,:2]-q[:,:,:2]);le(p[:,:,2]/T-q[:,:,2])
    le(abs(p[:,:h]-p[:,h:])-one[:,None,None])
    for j,w,cap in ((0,vol,d['truck_volume']),(0,mass,d['truck_weight']),
                    (1,vol*a['packing'],d['truck_volume']),(1,ec,d['truck_weight'])):
        le(q[:,:,0]*w[:,None]-tr[:,:,j]*cap)
    le(q[:,:,1]*mass[:,None]-d['ces_max_weight']);le(d['ltl_min_weight']*p[:,:,2]-q[:,:,2]*mass[:,None])
    le(tr[:,:,0].sum(0)+zt.sum(1)-d['entrance']);le(p[:,:,1].sum(0)-d['ces_count'])
    le((a['space']*vol)@stock[:,1:]-a['warehouse'][:,None])
    for z in range(d['zones']):
        ix=a['zone']==z
        for w,cap in ((vol,d['truck_volume']),(mass,d['truck_weight'])):
            le(w[ix]@q[ix,:,2]-cap*zt[:,z])
    value=float((a['truck_cost']*tr.sum((1,2))).sum()+d['admin']*p.sum()+T*(freq*a['holding']).sum())
    for key,qty,mult in (('loaded',q[:,:,2],mass),('empty',q[:,:,2],ec),('ces',q[:,:,1],mass)):
        w,y=s[key+'_w'],s[key+'_i'];eq(y.sum(2)-1);eq(w.sum(2)-qty*mult[:,None])
        if key=='ces':
            lo,hi=a['ces_lo'],a['ces_hi'];value+=float((a['ces_cost']*y).sum())
        else:
            lo,hi=a['ltl_lo'][:,None,:],a['ltl_hi'][:,None,:];value+=float((a['ltl_cost'][:,None,:]*w).sum())
        le(lo*y-w);le(w-hi*y)
    return dict(passed=bool(peak<=1e-5),objective=value,max_violation=peak)
