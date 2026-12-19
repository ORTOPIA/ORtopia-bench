"""P0078 registered large-instance feasibility checks."""

import numpy as np

def network(d,a):
    N,E=d['buses'],d['lines'];u,v=a['edges'].T
    incidence=np.zeros((E,N));incidence[np.arange(E),u]=1;incidence[np.arange(E),v]=-1
    core=incidence[:,1:];wb=a['susceptance'][:,None]*core
    shift=np.linalg.solve((core.T@wb).T,wb.T).T
    line=shift@core.T;den=1-np.diag(line)
    if np.any(den<1e-9):raise ValueError('Islanding line outage')
    lodf=line/den[None,:];np.fill_diagonal(lodf,-1)
    return incidence,shift,line,lodf

def verify(d,a,s):
    bad=dict(passed=False);H,G,N,E,K=(d[x] for x in ('hours','generators','buses','lines','offer_blocks'))
    shape={x:(H,G) for x in ('on','up','down','reserve','generation')};shape.update(bid=(H,G,K),angle=(H,N),flow=(H,E))
    if any(key not in s or np.shape(s[key])!=size or not np.isfinite(s[key]).all() for key,size in shape.items()):return bad
    x,z,w,r,y,bid,angle,f=(np.asarray(s[key]) for key in shape);tol=5e-5
    if any(np.any((q< -tol)|(q>1+tol)|(np.abs(q-np.rint(q))>1e-5)) for q in (x,z,w)):return bad
    if np.any(z[0]>tol) or np.any(w[0]>tol) or np.max(np.abs(x[1:]-x[:-1]-z[1:]+w[1:]),initial=0)>tol:return bad
    if np.any(r< -tol) or np.any(r.sum(axis=1)<a['reserve']-tol) or np.any(bid< -tol) or np.any(bid>a['width']+tol):return bad
    if np.any(np.abs(y-a['pmin']*x-bid.sum(axis=2))>tol):return bad
    delta=np.diff(y,axis=0)
    if np.any(delta>a['ramp_up']+tol) or np.any(-delta>a['ramp_down']+tol):return bad
    cap=a['pmax'];ru=a['ramp_up'];rd=a['ramp_down'];up=a['min_up'];down=a['min_down']
    g=np.arange(G)
    for t in range(H):
        for length,on in ((up,True),(down,False)):
            nstarts=np.zeros(G)
            for lag in range(min(t+1,int(length.max()))):nstarts+=np.where(length>lag,z[t-lag],0)
            allowed=x[t] if on else 1-x[np.maximum(0,t-length),g]
            if np.any(nstarts>allowed+tol):return bad
        stop=w[t+1] if t+1<H else np.zeros(G)
        if t+1==H:ceiling=cap*x[t]-(cap-ru)*z[t]
        else:
            m1=cap*x[t]-(cap-ru)*z[t]-np.where(up>1,cap-rd,np.maximum(ru-rd,0))*stop
            m2=cap*x[t]-(cap-rd)*stop-np.maximum(rd-ru,0)*z[t]
            ceiling=np.where(up>1,m1,np.minimum(m1,m2))
        if np.any(y[t]+r[t]>ceiling+tol):return bad
    inc,shift,_,lodf=network(d,a)
    inj=np.stack([np.bincount(a['bus'],weights=y[t],minlength=N)-a['demand'][t] for t in range(H)])
    if (np.any(abs(inj.sum(axis=1))>tol) or np.any(abs(angle[:,0])>tol) or
            np.any(abs(f-inj[:,1:]@shift.T)>tol) or np.any(abs(f-angle@inc.T*a['susceptance'])>tol) or np.any(abs(f)>a['normal']+tol)):return bad
    for c in range(E):
        post=f+f[:,c,None]*lodf[:,c]
        if np.any(abs(post)>a['emergency']+tol):return bad
    obj=float(x.ravel()@np.tile(a['on_cost'],H)+z.ravel()@np.tile(a['start_cost'],H)+(bid*a['marginal']).sum())
    return dict(passed=True,objective=obj,hours=H,physical_units=G,line_outages=E,post_outage_flow_checks=H*E*(E-1),startups=int(np.rint(z).sum()))
