"""Analytic economic-dispatch dual and nonlinear AC redispatch with clipped
generator droop. Certificates are for the original preventive controls."""
import numpy as np
import json,time,runpy
from pathlib import Path
from scipy.sparse import csc_matrix
from scipy.sparse.linalg import spsolve
from solve import store

def refine(d,tier,fn,end):
    root=Path(__file__).resolve().parent
    job=json.loads((root/'jobs.json').read_text())['P0438-'+tier]
    M=runpy.run_path(str(root/'repo'/job['prefix']/'solver_code/polar_shunt_corridor.py'))
    n=d['buses']
    line=d['circuits']
    i,j,g,b,ch=[np.asarray(line[k]) for k in ('origin','destination','conductance','susceptance','charging')]
    VL=np.asarray(d['voltage_limits'])
    L=np.asarray(d['generator_limits'])
    sh=np.asarray(d['shunt_limits'])
    c,h=np.asarray(d['active_cost']).T
    pen,penQ=np.asarray(d['mismatch_cost']).T
    droop=np.asarray(d['droop'])
    kset=d['outaged_circuits']
    assert min(g)>=0 and min(h)>0 and min(pen)>0 and min(penQ)>0 and min(d['overload_price'])>=0
    # Sum of real base injections equals load plus series dissipation.
    # g(vi^2+vj^2-2vi vj cos) >= g * distance(interval_i,interval_j)^2.
    # Use common Lagrange multiplier on this inequality, minimize over
    # each generator interval and unrestricted signed base imbalances.
    sep=np.maximum.reduce((VL[i,0]-VL[j,1],VL[j,0]-VL[i,1],np.zeros(len(i))))
    demand=sum(d['active_load'])+g@(sep**2)
    def grad(z):return np.clip((z-c)/(2*h),L[:,0],L[:,1])
    left,right=0.,.1
    for _ in range(80):
        lam=(left+right)/2
        if (grad(lam)+lam/(2*pen)).sum()<demand:left=lam
        else:right=lam
    p=grad(lam)
    lower=float(lam*demand+sum((c-lam)*p+h*p*p-lam**2/(4*pen)))-1.e-12
    store('dispatch_dual.json',dict(price=float(lam),required=float(demand),lower=lower))
    assert n%2==0 and d['reference_bus']==0
    ii=np.r_[i,i,j,j,np.arange(n)]
    jj=np.r_[i,j,i,j,np.full(n,n)]
    keep=jj!=0
    rc=ii[keep],(jj[keep]-1)
    def solve_at(v):
        # Economic dispatch over physical injections with angle variables.
        # In the base the multiplier clears network losses; under each
        # outage the scalar frequency response clears real imbalances.
        vv=v[i]*v[j]
        def rootflow(theta,price,lost,base):
            theta=theta.copy()
            for step in range(20):
                if lost<0:
                    raw=(price-c)/(2*h)
                    deriv=1/(2*h)
                    offset=price/(2*pen)
                    slope=1/(2*pen)
                else:
                    raw=base+droop*price
                    deriv=droop
                    offset=slope=0.
                gen=np.clip(raw,L[:,0],L[:,1])
                active=((raw>L[:,0])&(raw<L[:,1]))*deriv+slope
                f=M['flow'](d,v,theta)
                if lost>=0:f[lost]=0.
                p,q=M['injection'](d,f)
                resid=p-gen-offset
                if np.max(np.abs(resid))<1.e-11:return theta,price,gen,q
                angle=theta[i]-theta[j]
                co=vv*np.cos(angle)
                si=vv*np.sin(angle)
                da=g*si-b*co
                db=g*si+b*co
                if lost>=0:da[lost]=db[lost]=0.
                vals=np.r_[da,-da,db,-db,-active][keep]
                inc=spsolve(csc_matrix((vals,rc),shape=(n,n)),-resid)
                if not np.isfinite(inc).all():raise ValueError('Newton singular')
                theta[1:]+=inc[:-1]
                price+=inc[-1]
            raise ValueError('Newton iteration did not converge')
        cnt=len(kset)+1
        T=np.empty((cnt,n));P=np.empty_like(T);Q=np.empty_like(T);freq=np.zeros(cnt-1)
        T[0],price,P[0],Q[0]=rootflow(np.zeros(n),lam,-1,None)
        for idx,e in enumerate(kset):
            if idx%32==0 and time.monotonic()+4>=end:raise TimeoutError
            T[idx+1],freq[idx],P[idx+1],Q[idx+1]=rootflow(T[0],price/(2*np.mean(pen)),e,P[0])
        # At equal voltage every contingency admits all local reactive
        # outputs. Project to the generator / shunt interval intersection.
        low=np.maximum(sh[:,0],(Q-L[:,3])/(v*v))
        high=np.minimum(sh[:,1],(Q-L[:,2])/(v*v))
        B=np.clip(.5*(low+high),sh[:,0],sh[:,1])
        q=np.clip(Q-B*v*v,L[:,2],L[:,3])
        z=dict(encoding='condition_polar_controls_v1',voltage=dict(default=v.tolist(),changes=[]),angle=T,
               active=P,reactive=q,shunt=B,frequency=freq,additional_overload=[])
        report=M['replay'](d,dict(decision_values=z))
        if not report['passed']:raise ValueError(str(report))
        return z,report
    best=float('inf');hist=[]
    init=VL[:,:2].mean(1)
    sign=np.sign(init-init.mean())
    for shift in [.0024,.0016,.0008,0.,.003,.0028]:
        if time.monotonic()+8>=end:break
        try:z,r=solve_at(init-shift*sign)
        except (TimeoutError,ValueError):continue
        score=r['objective_recomputed']
        hist.append([shift,score])
        if score<best:
            best=score
            if score<job['old']['upper_bound']:
                store('check_native.json',r)
                np.savez_compressed('ac_control.npz',**{k:z[k]for k in ('active','reactive','angle','shunt','frequency')},voltage=z['voltage']['default'])
        if best<=lower:break
    store('ac_line_search.json',hist)
    out=dict(lower_bound=lower,method='voltage-separation economic dual; preventive generation and nonlinear sparse Newton outage redispatch')
    if np.isfinite(best):
        assert lower<=best+1.e-10
        out['upper_bound']=float(best+1.e-12)
    return out

