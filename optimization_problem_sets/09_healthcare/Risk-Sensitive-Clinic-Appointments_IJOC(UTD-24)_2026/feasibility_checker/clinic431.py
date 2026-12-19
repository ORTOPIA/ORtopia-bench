"""P0431 registered large-instance feasibility checks."""

import numpy as np

def risks(d,a,order,times):
    z=a['service'];N,I,J=z.shape
    finish=np.zeros(N);before=np.empty((N,I))
    for i,j in enumerate(order):
        before[:,i]=np.maximum(finish,times[i])
        finish=before[:,i]+z[:,i,j]
    return before,finish

def tail(values,beta):
    vals=np.sort(values,axis=0)[::-1];mass=beta*len(vals);k=int(mass)
    return (vals[:k].sum(axis=0)+(mass-k)*vals[k])/mass

def verify(d,a,s):
    order=s['order'];y=s['times'];eta=s['eta'];g0=s['gamma0'];beta=d['beta'];T=d['horizon'];I=len(y)
    before,finish=risks(d,a,order,y)
    delay=(1-1/beta)*eta-y+np.maximum(before,eta[None,:]).mean(axis=0)/beta
    offsets=d['phi']/beta*np.arange(I)**((d['p']-1)/d['p'])
    tol=2e-5
    ok=(np.array_equal(np.bincount(order,minlength=len(a['type_count'])),a['type_count'])
        and np.max(np.abs(y-np.rint(y)))<=tol and y.min()>=-tol and y.max()<=T+tol and np.min(np.diff(y))>=-tol
        and np.all(delay[1:]+offsets[1:]<=a['tolerance'][order[1:]]+tol) and np.all(g0+tol>=np.maximum(np.maximum(finish,T),eta[0])))
    obj=(1-1/beta)*eta[0]-T+g0.mean()/beta
    return dict(passed=bool(ok),objective=float(obj),schedule_overtime_cvar=float(tail(np.maximum(finish-T,0),beta)))
