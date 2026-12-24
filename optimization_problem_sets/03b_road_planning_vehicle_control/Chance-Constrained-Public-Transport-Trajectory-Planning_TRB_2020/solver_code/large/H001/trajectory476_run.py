"""Continuous-model bounds and timed joint approach / recourse search."""
from fractions import Fraction
import json,math,os,signal,socket,time
from pathlib import Path
import numpy as np
import trajectory476 as m
from core import save,sha


def outward(q,up):
    v=float(q)
    if (up and Fraction(v)<q) or (not up and Fraction(v)>q):return math.nextafter(v,math.inf if up else -math.inf)
    return v


def positions(u):
    x=np.zeros(u.shape,'i4');x[:,1:]=2*np.cumsum(u[:,:-1],axis=1,dtype='i4')
    return x


def neighborhood(d,a,ids,control,cost,table,rng):
    # Equal and opposite velocity changes keep every later position and terminal
    # condition unchanged. Check every newly affected chance constraint before adoption.
    t=int(rng.integers(d['common_periods'],d['periods']-3));end=min(d['periods']-2,t+int(rng.integers(1,12)))
    z=control[ids].copy();change=rng.choice([-3,-2,-1,1,2,3],len(ids)).astype('i2')
    z[:,t]+=change;z[:,end]-=change
    ok=((z[:,[t,end]]>=0)&(z[:,[t,end]]<=d['legal_speed'])).all(axis=1)
    x=positions(z);net=np.zeros(len(ids),'i8')
    for k in range(t,end+1):
        dist=a['light']-x[:,k,None]
        lo,up,c=(region[k,ids] for region in table)
        jam=np.any((dist>=lo)&(dist<=up),axis=1);dis=np.any((dist>=1)&(dist<=c),axis=1)
        ok&=(~jam|(z[:,k]==0))&(~dis|(z[:,k]==10))
        # Over (t,end] positions move by twice the first perturbation.
        ref=int(a['reference'][k]);shift=2*change.astype('i8') if k>t else 0
        net+=int(a['Q'][k])*(2*(x[:,k]-ref)*shift-shift**2)
    for k in (t,end):
        new=z[:,k].astype('i8');old=control[ids,k].astype('i8');net+=int(a['R'][k])*(new**2-old**2)
    better=ok&(net<0);j=ids[better]
    control[j]=z[better];cost[j]+=net[better]


def search(out,d,a,seconds):
    start=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    w,n,c=[d[k] for k in ('scenarios','periods','common_periods')];ids=np.arange(w);rng=np.random.default_rng(476)
    tab=m.tables(d,a,ids);count=0;best=None;last=-1e9
    common=np.full(c,min(6,d['legal_speed']),'i2')
    p=np.tile([d['legal_speed'],4,16,n//3],(w,1));lo=m.lower(d,a)
    cost,f,pos,u=m.travel(d,a,ids,p,common,tab,record=True)
    if not f.all():raise ValueError('Initial computed joint trajectory did not reach every terminal')
    while True:
        total=int(cost.sum());elapsed=(time.monotonic_ns()-start)/1e9
        if (best is None or total<best) and (best is None or elapsed-last>=min(10.,seconds/5)):
            tmp=out/'trajectory-control.npz.pending'
            with tmp.open('wb') as h:np.savez_compressed(h,control=u.astype('i1'),exact_double_scenario_sum=np.int64(total))
            tmp.replace(out/'trajectory-control.npz');best=total;last=elapsed
        count+=1;choice=rng.random()
        if choice<.025:
            other=common.copy();first=int(rng.integers(c));second=int(rng.integers(first+1,c+1))
            other[first:second]=np.clip(other[first:second]+int(rng.choice([-1,1])),1,8)
            val,feas,_,candidate=m.travel(d,a,ids,p,other,tab,record=True)
            if feas.all() and val.sum()<cost.sum():common=other;u=candidate;cost=val
        else:
            selected=rng.choice(w,size=min(192,w),replace=False)
            if choice<.75:neighborhood(d,a,selected,u,cost,tab,rng);continue
            p2=np.stack([rng.integers(8,15,len(selected)),rng.integers(1,12,len(selected)),rng.integers(-30,37,len(selected)),rng.integers(12,56,len(selected))],axis=1)
            val,feas,_,candidate=m.travel(d,a,selected,p2,common,tuple(t[:,selected] for t in tab),record=True)
            ok=feas&(val<cost[selected]);j=selected[ok];u[j]=candidate[ok];cost[j]=val[ok];p[j]=p2[ok]

