"""Dyadic driving policies, full-cone primal enclosures, and integer dual witnesses."""
import math,time
import numpy as np
from core import save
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


def direction(D,w,radius):
    mag=np.maximum(1,np.max(abs(D),axis=-1));z=Z*w
    for r in (radius,radius//2,radius//4):
        v=Z*w+D*r//mag[...,None];choose=in_both(v,w)&((z==Z*w).all(axis=-1))
        z=np.where(choose[...,None],v,z)
    return z


def axial(w,L,which):
    dirs=L[:,0]+L[:,2] if which==0 else L[:,0]+L[:,1]+L[:,3]
    mag=np.maximum(1,abs(dirs).max(axis=1));z=Z*w
    for r in (160,128,96,80,64,48,32,16,8):
        test=Z*w+dirs*r//mag[:,None];ok=in_both(test,w)&((z==Z*w).all(axis=1))
        z[ok]=test[ok]
    return z


def certified(d,a,u,split_code=None,z_witness=None,run_search=False,iteration=0):
    p,v=states(d,a,u);T,V=p.shape;cost=0;dual1=np.zeros(V,np.int64);dual2=np.zeros(V,np.int64);lower=0
    if run_search:split_code=np.empty((T,V),dtype=np.int8);z_witness=np.empty((T,V,4),dtype=np.int16)
    if (split_code.shape!=(T,V) or z_witness.shape!=(T,V,4) or z_witness.dtype.kind not in 'iu'
            or (not run_search and (np.any(z_witness< -8*Z) or np.any(z_witness>8*Z)))):raise ValueError('Invalid certificate shape')
    if run_search:
        means,ells,_,_=case.parameters(a);zp=axial(means,ells,0);zv=axial(means,ells,1)
    for t in range(T-1,-1,-1):
        pc=a['profile'][t];w,L,mu,tr,D=stage(a,pc,p[t],v[t])
        if run_search:
            costs=np.stack([upper_stage(D,w,tr,j) for j in range(5)]);choice=np.argmin(costs,axis=0);split_code[t]=choice;cost+=int(costs.min(axis=0).sum())
            z=direction(D,w,8+8*(iteration%10))
            if iteration%4:
                bias=(dual1>0) if iteration%4==1 else (dual1>=0)
                z=np.where(bias[:,None],zp[pc],z)
                if iteration%4==3:z=np.where(((dual1==0)&(dual2>=0))[:,None],zv[pc],z)
            z_witness[t]=z
        else:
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


def policy(d,a,rng,iteration):
    T,V=d['stages'],d['vehicles'];u=np.zeros((T,V),np.int8);u[0]=-a['initial_speed32']
    pattern=np.array([1,0,-1,-1,0,1],np.int8)
    m,L,mu,tr=case.parameters(a)
    for h in range(1,T-5,6):
        pc=a['profile'][h];trend=np.sign(mu[pc,0]+mu[pc,2])
        if iteration%6==0:height=rng.integers(-8,9,V,dtype=np.int8)
        else:height=np.clip(trend*(2+iteration%7)+rng.integers(-4,5,V),-9,9).astype(np.int8)
        u[h:h+6]=pattern[:,None]*height
    return u


def replay(d,a,sol):
    if sol is None:return dict(passed=False)
    lo,_,_,_=certified(d,a,sol['dual_controls'],sol['dual_split'],sol['z'])
    _,hi,_,_=certified(d,a,sol['primal_controls'],sol['split'],sol['primal_z'])
    return dict(passed=lo<=hi,objective=hi/DEN,upper_bound=hi/DEN,lower_bound=lo/DEN,
                lower_ticks=lo,upper_ticks=hi,denominator=DEN,
                model_scope='Cooperative fleet extension of the full two-ellipsoid relaxed SDP (68)-(78). The native finite-support LP is a lower relaxation. The integer witnesses cover both complete cones and all continuous controls.',
                lower_source='Exact interior intersection witnesses for both full moment ellipsoids plus integer dynamics/safety dual.',
                upper_source='Feasible fleet trajectories and both conic support norms with outward, integer-checked square roots.')


def search(d,a,root,model):
    model.Params.TimeLimit=min(720.,model.Params.TimeLimit);rng=np.random.default_rng(47721);num=0;lo=None;hi=None;best={}
    def step():
        nonlocal num,lo,hi
        u=policy(d,a,rng,num);l,h,sp,z=certified(d,a,u,run_search=True,iteration=num);change=False
        if lo is None or l>lo:
            lo=l;best.update(dual_controls=u,dual_split=sp,z=z);change=True
        if hi is None or h<hi:
            hi=h;best.update(primal_controls=u,split=sp,primal_z=z);change=True
        if change:
            with (root/'budget-checkpoint.pending').open('wb') as f:np.savez(f,__objective__=hi/DEN,**best)
            (root/'budget-checkpoint.pending').replace(root/'budget-checkpoint.npz')
        num+=1;save(root/'algorithm-progress.json',dict(trajectories_and_duals=num,lower_ticks=lo,upper_ticks=hi,denominator=DEN,time=time.time()))
    def run(when):
        if when=='before':step();return
        while True:step()
    return run
