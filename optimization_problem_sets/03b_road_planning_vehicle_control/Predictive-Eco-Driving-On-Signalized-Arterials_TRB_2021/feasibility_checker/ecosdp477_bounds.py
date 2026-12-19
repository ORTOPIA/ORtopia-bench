"""P0477 registered large-instance feasibility checks."""

import numpy as np
import ecosdp477 as case

Z=64

DEN=512*Z

def states(d,a,u):
    T,V=d['stages'],d['vehicles'];u=np.asarray(u)
    if u.shape!=(T,V) or u.dtype.kind not in 'iu' or np.any(u< -16) or np.any(u>16):raise ValueError('Invalid dyadic accelerations')
    p=np.empty((T,V),dtype=np.int32);v=np.empty_like(p);pos=np.zeros(V,np.int32);speed=a['initial_speed32'].astype(np.int32)
    for t in range(T):
        p[t]=pos;v[t]=speed;k=u[t].astype(np.int32)
        lim=a['preceding_mean128'][t].astype(np.int32)-256;rr=a['red'][t]
        if (np.any(pos+4*speed>lim-a['headway_margin128'][t]) or np.any(pos[rr]>lim[rr]-a['raw_margin128'][t,rr]) or
                np.any(speed>a['speed_limit32'][t]) or np.any(speed< -d['base_speed']*32) or
                np.any(pos[1:]+4*speed[1:]-pos[:-1]>a['physical_gap_margin128'][1:])):raise ValueError('Physical constraints violated')
        pos=pos+2*speed+k;speed=speed+k
    return p,v

def stage(a,pc,p,v):
    m,L,mu,tr=case.parameters(a);w=m[pc];ell=L[pc];cm=mu[pc]
    q=32*cm-2*np.stack((p+4*v,4*v,p,4*v),axis=-1)
    return w,ell,cm,tr[pc],np.einsum('...ij,...i->...j',ell,q)

def split(typ,D,m):
    # Five candidate splits of the complete two-cone infimal convolution.
    # A perpendicular component permits simultaneous activity of both ellipsoids.
    if typ==0:return np.zeros_like(D)
    if typ==1:return D
    if typ==2:return D//2
    v=(D*m).sum(axis=-1);rho=(m*m).sum(axis=-1);para=v[...,None]*m//rho[...,None]
    if typ==3:return (D-para)//2 + para
    if typ==4:return (D+para)//2-para
    raise ValueError('Unknown split code')

def ceil_sqrt(x):
    # Floating square root is an initial guess. Both integer comparisons
    # are checked before using the result in a certified enclosure.
    if np.any(x<0) or x.max(initial=0)>2**55:raise ValueError('Square-root domain')
    s=np.asarray(np.sqrt(x),dtype=np.int64);s-=s*s>x;s+=s*s<x
    if np.any(s*s<x) or np.any((s>0)&((s-1)**2>=x)):raise ValueError('Failed square-root enclosure')
    return s

def upper_stage(D,w,tr,code):
    A=split(code,D,w);B=D-A;dot=np.sum(w*A,axis=-1)
    rad=20*np.sum(A*A,axis=-1)-3*dot*dot
    return 64*tr+dot+ceil_sqrt(rad)+4*(B*w).sum(axis=-1)+4*ceil_sqrt((B*B).sum(axis=-1))

def in_both(z,m):
    rho=(m*m).sum(axis=-1);v=z-(Z//2)*m
    return (((20-3*rho)*np.sum(v*v,axis=-1)+3*np.sum(m*v,axis=-1)**2<=5*(20-3*rho)*Z*Z)&
            (np.sum((z-2*Z*m)**2,axis=-1)<=4*Z*Z))

def certified(d,a,u,split_code,z_witness):
    p,v=states(d,a,u);T,V=p.shape;cost=0;dual1=np.zeros(V,np.int64);dual2=np.zeros(V,np.int64);lower=0
    if (split_code.shape!=(T,V) or z_witness.shape!=(T,V,4) or z_witness.dtype.kind not in 'iu'
            or ((np.any(z_witness< -8*Z) or np.any(z_witness>8*Z)))):raise ValueError('Invalid certificate shape')
    for t in range(T-1,-1,-1):
        pc=a['profile'][t];w,L,mu,tr,D=stage(a,pc,p[t],v[t])
        choice=split_code[t]
        if not np.all(np.isin(choice,np.arange(5))):raise ValueError('Invalid cone split')
        for j in range(5):
            mask=choice==j
            if mask.any():cost+=int(upper_stage(D[mask],w[mask],tr[mask],j).sum())
        z=z_witness[t].astype(np.int64)
        if not np.all(in_both(z,w)):raise ValueError('Support witness outside moment ellipsoid')
        world=np.einsum('nij,nj->ni',L,z)
        c=2048*tr+np.sum(32*mu*world,axis=-1)
        bp=-2*(world[:,0]+world[:,2]);bv=-8*(world[:,0]+world[:,1]+world[:,3])
        # Eliminate the current acceleration over the entire original interval.
        lower+=int(np.sum(c-16*abs(dual1+dual2)))
        bp=bp+dual1;bv=bv+2*dual1+dual2
        # Nonnegative multipliers of the original safe-headway and speed
        # inequalities; choose them to suppress unfavorable costate growth.
        lag=np.maximum(-bp,0);head=a['preceding_mean128'][t].astype(np.int64)-a['headway_margin128'][t]-256
        lower-=int((lag*head).sum());bp=bp+lag;bv=bv+4*lag
        if t>0:
            low_speed= -d['base_speed']*32;max_speed=a['speed_limit32'][t].astype(np.int64)
            lower+=int(np.where(bv>0,bv*low_speed,bv*max_speed).sum());bv=np.zeros_like(bv)
        dual1,dual2=bp,bv
    lower+=int((dual2*a['initial_speed32']).sum());upper=cost*32
    if lower>upper:raise ValueError('Contradictory global bounds')
    return lower,upper,split_code,z_witness

def replay(d,a,sol):
    if sol is None:return dict(passed=False)
    lo,_,_,_=certified(d,a,sol['dual_controls'],sol['dual_split'],sol['z'])
    _,hi,_,_=certified(d,a,sol['primal_controls'],sol['split'],sol['primal_z'])
    return dict(passed=lo<=hi,objective=hi/DEN,upper_bound=hi/DEN,lower_bound=lo/DEN,
                lower_ticks=lo,upper_ticks=hi,denominator=DEN,
                model_scope='Cooperative fleet extension of the full two-ellipsoid relaxed SDP (68)-(78). The native finite-support LP is a lower relaxation. The integer witnesses cover both complete cones and all continuous controls.',
                lower_source='Exact interior intersection witnesses for both full moment ellipsoids plus integer dynamics/safety dual.',
                upper_source='Feasible fleet trajectories and both conic support norms with outward, integer-checked square roots.')
