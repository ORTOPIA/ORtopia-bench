"""P0493 registered large-instance feasibility checks."""

import numpy as np
from scipy import special

def profile_values(a):
    # Options are both sites open, left only, right only. Gas always has both.
    ev=a['ev'];gas=a['gas'];total=ev+gas;fr=a['free'];cap=a['cap'];centre=a['centre']
    sigma=.375*np.sqrt(np.sum(fr.astype(float)**2,axis=(1,2)));result=[]
    def roads(flow):
        q=flow[:,:,None];return fr*(1+.15*((q/cap)**4+6*centre**2*q/cap**4))
    for mode in range(3):
        base=ev if mode==1 else np.zeros(len(ev));slope=total if mode==0 else gas
        low=np.zeros(len(ev));hi=low+1
        for _ in range(54):
            p=(low+hi)/2;l=base+slope*p;q=np.stack([l,total-l],axis=1)
            terms=roads(q).sum(axis=2);up=p<special.ndtr((terms[:,1]-terms[:,0])/sigma)
            low=np.where(up,p,low);hi=np.where(up,hi,p)
        prob=(low+hi)/2;l=base+slope*prob;q=np.stack([l,total-l],axis=1)
        tt=roads(q);g=np.stack([gas*prob,gas*(1-prob)],axis=1)
        cost=(q*tt.sum(axis=2)).sum(axis=1)+(.03125*11.063927*g[:,:,None]*tt*np.exp(.008493*a['length']/tt)).sum(axis=(1,2))
        result.append((prob,cost))
    return np.array([s[0] for s in result]),np.array([s[1] for s in result])

def wait(load,mu,k):
    return np.where(k==1,load/(mu-load),4*mu*load/(4*mu**2-load**2))

def site_choice(a,load):
    mu=a['mu'].astype(float);unit=a['unit_cents']/16
    one=unit+wait(load,mu,1);two=2*unit+wait(load,mu,2)
    return (1+(two<one)).astype(np.uint8),a['fixed_cents']/16+np.minimum(one,two)

def evaluate(d,a,opened,chargers=None):
    p,c=profile_values(a);u,v,pc=(a[k] for k in ('left','right','profile'));n=d['sites'];ev=a['ev'][pc]
    if opened.shape!=(n,) or not np.all(opened[u]|opened[v]):raise ValueError('Uncovered OD')
    mode=np.where(~opened[u],2,np.where(~opened[v],1,0));l=np.where(mode==1,ev,np.where(mode==2,0,p[0,pc]*ev))
    arr=np.bincount(u,l,n)+np.bincount(v,ev-l,n)
    if chargers is None:chargers=np.where(opened,site_choice(a,arr)[0],0).astype(np.uint8)
    elif np.any(opened!=(chargers>0)) or np.any(chargers>2):raise ValueError('Invalid charger plan')
    m=a['mu'].astype(float)
    val=c[mode,pc].sum()+np.sum(opened*a['fixed_cents']/16+chargers.astype(float)*a['unit_cents']/16+wait(arr,m,np.maximum(chargers,1)))
    return float(val),chargers

def verify(d,a,sol):
    k=np.asarray(sol['chargers'])
    if k.shape!=(d['sites'],) or not np.all(np.isin(k,[0,1,2])):return dict(passed=False,objective=0)
    try:val,_=evaluate(d,a,k>0,k)
    except ValueError:return dict(passed=False,objective=0)
    return dict(passed=True,objective=val,closed_sites=int(np.sum(k==0)),two_charger_sites=int(np.sum(k==2)))
