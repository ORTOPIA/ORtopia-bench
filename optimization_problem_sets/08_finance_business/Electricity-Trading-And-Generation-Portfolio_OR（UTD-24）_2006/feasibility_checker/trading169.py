"""P0169 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    T,J,m=d['periods'],d['segments'],d['units'];days=J//2;trade,delivery=np.triu_indices(T)
    F=s['forward'];FG=s['gas'];G=s['generation'];on=s['on'];tol=1.e-5
    if not all(np.isfinite(v).all() for v in (F,FG,G,on)):return dict(passed=False,objective=0.)
    ok=np.max(np.abs(on-np.rint(on)))<=tol and np.all(on>=-tol) and np.all(on<=(a['available']&a['forced'])+tol)
    ok &= np.all(G>=a['minimum']*on-tol) and np.all(G<=a['capacity']*on+tol)
    ok &= np.all(F>=-tol) and np.all(F<=a['tradelimit']+tol) and np.all(FG>=-tol)
    positions=a['holdings'].copy();ZP=np.zeros(T);ZG=np.zeros(T);gas=a['gasinitial'].copy()
    for tau in range(T):
        rows=trade==tau;t=delivery[rows];f=F[rows]
        ok &= np.all(f.sum(axis=0)<=d['liquidity']*positions[t].sum(axis=0)+tol)
        positions[t]+=f;ok &= np.all(positions[t]<=a['holdlimit'][rows]+tol)
        ZP[t]+=days*np.sum((f[:,:,0]-f[:,:,1])*a['hours']*a['pp'][rows],axis=1)
        ZG[t]+=FG[rows]*a['pg'][rows];gas[t]+=FG[rows]
    for lag in range(1,max(a['minup'].max(),a['mindown'].max())):
        previous=np.concatenate([a['initially'][:,None,:],on[:,:-1]],axis=1)[:,:J-lag]
        delta=on[:,:J-lag]-previous
        ok &= np.all(delta[:,:,a['minup']>lag]<=on[:,lag:,a['minup']>lag]+tol)
        ok &= np.all(-delta[:,:,a['mindown']>lag]<=1-on[:,lag:,a['mindown']>lag]+tol)
    fuel=[]
    for k in range(3):
        units=a['kind']==k;fuel.append((a['intercept'][units]+G[:,:,units]*a['slope'][units]).sum(axis=2))
    ok &= np.max(np.abs(gas-fuel[0].sum(axis=1)))<max(tol,1.e-7*np.max(gas))
    net=positions[:,:,0]-positions[:,:,1]
    spot=a['demand']-G.sum(axis=2)-net[:,a['peak']]
    charge=ZG[:,None]/J+a['coalprice'][:,None]*fuel[1]+a['nucprice'][:,None]*fuel[2]
    p=((a['demand']*d['regulated']-spot*a['spot'])*a['hours'][a['peak']]-charge).reshape(T,days,2).sum(axis=2)-ZP[:,None]/days
    ok &= p.min()>=-d['loss_limit']-tol and np.all(p.sum(axis=1)>=a['required']-tol)
    return dict(passed=bool(ok),objective=float(p.sum()),worst_day=float(p.min()),minimum_period_profit=float(p.sum(axis=1).min()))
