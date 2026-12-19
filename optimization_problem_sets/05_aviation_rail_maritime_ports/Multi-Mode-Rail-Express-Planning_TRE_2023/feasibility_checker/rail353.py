"""P0353 registered large-instance feasibility checks."""

import numpy as np

def global_nodes(d,od,tail,head):
    o,b,n=(d[k] for k in ('origins','destinations','intermediate'))
    return np.where(tail==-1,od[0],o+b+tail),np.where(head==n,o+od[1],o+b+head)

def verify(d,arch,s):
    a=dict(arch) if hasattr(arch,'files') else arch
    y,r,n=(d[k] for k in ('od_pairs','classes','intermediate'));o=d['origins'];od=a['od']
    amt,act,coach,opened,theta,pp,rr,u,v=(s[f] for f in ('amount','active','coaches','open','departure','od','cargo_class','tail','head'))
    if (amt.shape!=(y,3,r) or act.shape!=amt.shape or any(arr.shape!=(y,) for arr in (coach,opened,theta))
            or not len(pp)==len(rr)==len(u)==len(v) or not all(np.isfinite(arr).all() for arr in s.values())
            or any(not np.issubdtype(z.dtype,np.integer) for z in (pp,rr,u,v))
            or any(np.any((z<lo)|(z>hi)) for z,lo,hi in ((pp,0,y-1),(rr,0,r-1),(u,-1,n-1),(v,0,n)))):
        return dict(passed=False,objective=0.)
    peak=float(max(s['integer_error']))
    def bad(z):
        nonlocal peak
        peak=max(peak,float(np.max(z,initial=0.)))
    q=a['demand'];tau=d['unload_time'];c6=d['time_cost']
    for arr in (act,coach,opened):bad(abs(arr-np.rint(arr)))
    bad(-amt);bad(-act);bad(act-1);bad(1-coach);bad(coach-3);bad(-opened);bad(opened-1);bad(-theta)
    bad(amt.sum(axis=1)-q);bad(amt-q[:,None,:]*act)
    terminal=np.zeros_like(a['station']);np.add.at(terminal,od[:,0],amt.sum(axis=(1,2)));np.add.at(terminal,o+od[:,1],amt.sum(axis=(1,2)))
    bad(terminal-a['station'])
    bad(amt[:,0].sum(axis=1)-a['train_cap'][:,0]);bad(amt[:,2].sum(axis=1)-a['train_cap'][:,1])
    bad(amt[:,1].sum(axis=1)-d['coach_capacity']*coach)
    bad(amt[:,:2].sum(axis=2)[:,:,None]-a['dwell_capacity'])
    fixed=a['fixed_time']+a['fixed_run'];l=fixed[:,:,None]<=a['due']
    bad(act[:,:2]*(a['ready']-a['fixed_time'][:,:,None]));bad(act[:,:2]-l)
    bad((fixed[:,:,None]+2*tau*amt[:,:2])*l-a['due'])
    bad(act[:,2]-opened[:,None]);bad(act[:,2]*(a['ready']-theta[:,None]))
    value=(amt*(a['price']-2*d['handling'])).sum()-(a['shortfall']*(q-amt.sum(axis=1))).sum()
    value-=(a['reserved_distance']*a['cost_coef'][:,1]*amt[:,1].sum(axis=1)+d['coach_cost']*coach+a['open_cost']*opened).sum()
    value-=c6*((act[:,:2]*(a['fixed_time'][:,:,None]-a['ready'])).sum()+(act[:,2]*(theta[:,None]-a['ready'])).sum())
    tracks=np.zeros_like(a['distance'])
    for p in range(y):
        for h in range(r):
            group=(pp==p)&(rr==h);tail=u[group];head=v[group];links=dict(zip(tail,head))
            if len(links)!=len(tail):return dict(passed=False,objective=0.)
            cur=-1;seen=set()
            while cur in links:
                if cur in seen:return dict(passed=False,objective=0.)
                seen.add(cur);cur=links.pop(cur)
            if cur!=n or links or len(seen)<2:return dict(passed=False,objective=0.,reason='invalid dedicated path')
            gi,gj=global_nodes(d,od[p],tail,head)
            bad(theta[p]+a['run'][gi,gj].sum()+2*tau*amt[p,2,h]-a['due'][h])
            value-=amt[p,2,h]*a['cost_coef'][p,2]*a['distance'][gi,gj].sum()
            np.add.at(tracks,(gi,gj),amt[p,2,h])
    bad(tracks-a['track_capacity'])
    return dict(passed=bool(peak<=1e-5),objective=float(value),max_violation=peak)
