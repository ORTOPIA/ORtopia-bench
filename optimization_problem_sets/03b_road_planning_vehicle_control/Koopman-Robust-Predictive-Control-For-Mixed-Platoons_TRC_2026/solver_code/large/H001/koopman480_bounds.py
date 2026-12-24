"""Rational identification and outward/inward integer zonotope enclosures."""
from fractions import Fraction as F
import time
import numpy as np
from core import save
P=65536
C=2**22


def inverse(mat):
    n=len(mat);tab=[[F(int(mat[i,j])) for j in range(n)]+[F(i==j) for j in range(n)] for i in range(n)]
    for j in range(n):
        k=next(k for k in range(j,n) if tab[k][j]);tab[j],tab[k]=tab[k],tab[j];v=tab[j][j]
        tab[j]=[x/v for x in tab[j]]
        for k in range(n):
            if k!=j:
                v=tab[k][j];tab[k]=[x-v*y for x,y in zip(tab[k],tab[j])]
    return np.array([row[n:] for row in tab],object)


def coefficients(d,a):
    out=[];T=d['identification_periods']
    for obs,inputs in zip(a['offline_state256'],a['offline_inputs16384']):
        x=obs.T.astype(np.int64);z=np.vstack([x*64,np.maximum(0,2*x[0]+x[1])*4])
        phi=np.vstack((z[:,:-1],inputs.T)).astype(np.int64);Y=z[:,1:T+1];U=phi[:,:T]
        inv=inverse(U@U.T);D=(16384*U.T).astype(object)@inv;M=(Y@U.T).astype(object)@inv
        E=(16384*Y.T).astype(object)@inverse(Y@Y.T)
        residual=abs(z[:,T+1:]-M@phi[:,T:])/16384
        sig=np.array([-int((-max(row)*4096)//1)*(P//4096) for row in residual],np.int64)
        ticks=lambda mat:np.array([[int(val*C//1) for val in row] for row in mat],np.int64)
        mq,dq,eq=map(ticks,(M,D,E))
        biggest=int(max(abs(mq).max(),abs(dq).max(),abs(eq).max()))+1
        if 40*biggest*64*P>2**61:raise ValueError('Coefficient and input ranges exceed int64 certificate capacity')
        out.append((mq,dq,eq,sig))
    return out


def ceildiv(n,d):return -np.floor_divide(-n,d)


def start(a,ids):
    x=a['initial256'][ids].astype('i8')*(P//256)
    return np.c_[x,np.maximum(0,2*x[:,0]+x[:,1])//16]


def enclosure(v,eps,u,cert,err,radius,d):
    """Bounds for the exact nominal center, its full radius, and an inner interval."""
    mq,dq,eq,sig=cert;absM=abs(mq)+1;absD=abs(dq)+1;absE=abs(eq)+1
    dr=int(d['disturbance_radius']*P);pr=int(d['perturbation_radius']*P);tol=int(d['projection_error']*P)
    ext=np.c_[v,u,eps,np.zeros(len(u),dtype='i8')]
    if max(np.abs(ext).max(),err.max(),radius.max())>8*P:raise ValueError('Envelope exceeds checked integer range')
    # Errors of all 40 dot products are bounded with |floor(CD)-CD|<1.
    zz=abs(ext@dq.T)
    total=zz.sum(axis=1);quant=len(dq)*abs(ext).sum(axis=1)+err@absD[:,:3].sum(axis=0)
    inputs=(absD[:,4].sum()*dr+absD[:,5].sum()*pr)
    sup=P+ceildiv(total+quant+radius@absD[:,:3].sum(axis=0)+inputs,C)
    inf=P+np.maximum(0,(total-quant)//C)
    # Componentwise outer radii account for matrix error times old generators.
    rnew=ceildiv(radius@absM[:,:3].T+absM[:,4]*dr+absM[:,5]*pr,C)+ceildiv(sup[:,None]*sig,P)
    inn=(np.maximum(abs(mq[:,4])-1,0)*dr+np.maximum(abs(mq[:,5])-1,0)*pr)//C+(inf[:,None]*sig)//P
    y=(ext@mq.T)//C
    e=1+ceildiv(abs(ext).sum(axis=1)[:,None]+err@absM[:,:3].T,C)
    proj=P+ceildiv(abs(y@eq.T).sum(axis=1)+len(eq)*abs(y).sum(axis=1)+(rnew+e)@absE.sum(axis=0),C)
    outer=rnew[:,:2]+ceildiv(tol*proj[:,None],P)+e[:,:2]
    inner=inn[:,:2]+tol-e[:,:2]
    if np.any(inner<0):raise ValueError('No certified interior output interval')
    return y,e,rnew,outer,inner


def bounds(d,a,u,certs,states=None):
    T,V=d['periods'],d['platoons']
    if u.shape!=(T,V) or u.dtype.kind not in 'iu' or np.any(abs(u.astype('i8'))>P):raise ValueError('Control bounds')
    if V>1 and np.any(abs(np.diff(u.astype('i8'),axis=1))>a['coupling256'][1:].astype('i8')*(P//256)):raise ValueError('Neighbor coupling')
    if states is None:states=np.empty((T,V,2),dtype='i4');create=True
    else:
        if states.shape!=(T,V,2) or states.dtype.kind not in 'iu' or abs(states.astype('i8')).max()>4*P:raise ValueError('State dimension or range')
        create=False
    cost=0;positive=0;min_slack=100*P;min_r=100*P
    for j,cert in enumerate(certs):
        ids=np.flatnonzero(a['profile']==j)
        if not len(ids):continue
        y=start(a,ids);eps=a['lead256'][ids].astype('i8')*(P//256)
        err=np.zeros_like(y);radius=np.zeros_like(y);mq,dq,eq,sig=cert
        for t in range(T):
            cmd=u[t,ids].astype('i8');ref=a['reference256'][t,ids].astype('i8')*(P//256)
            if t==0:
                # For |u0|<=1/8, both endpoints of every interval are inside
                # the coordinatewise hull evaluated at -1/8 and +1/8:
                # the center is affine and its first-step radius is convex.
                worst=[]
                for s in (-1,1):
                    c,_,_,r,_=enclosure(y,eps,np.full(len(ids),s*(P//8),'i8'),cert,err,radius,d)
                    worst.append((c[:,:2]-r,c[:,:2]+r))
                low=np.minimum(worst[0][0],worst[1][0]);high=np.maximum(worst[0][1],worst[1][1])
                away=np.maximum(low-ref,ref-high)
                positive+=int(np.sum(np.max(away,axis=1)>=P//8))
            y,err,radius,outer,inner=enclosure(y,eps,cmd,cert,err,radius,d);center=y[:,:2]
            slack=a['state_limit256'].astype('i8')*(P//256)-abs(center-ref)-outer
            min_slack=min(min_slack,int(slack.min()));min_r=min(min_r,int(inner.min()))
            if np.any(slack<0):raise ValueError('Robust box is not certified safe')
            if create:states[t,ids]=np.clip(ref,center-inner,center+inner)
            chosen=states[t,ids].astype('i8')
            if np.any(abs(center-chosen)>inner):raise ValueError('Output outside verified inner reach')
            cost+=int((8*(chosen-ref)**2*a['q']).sum())+int((cmd**2).sum())
    # Each flagged component costs at least 1/64 when |u0|<=1/8. Above
    # this threshold the true control term alone is >=1/512.
    lower=positive*(8*P**2//512)
    if lower>cost:raise ValueError('Inconsistent exact bounds')
    return lower,cost,states,min_slack,min_r


def policy(d,a,rng,j):
    ref=a['reference256'].astype('i4');T,V=d['periods'],d['platoons']
    if j==0:return np.zeros((T,V),'i4')
    scale=8+(j*11)%36;mix=.1+.1*(j%7)
    v=scale*(mix*ref[:,:,0]+(1-mix)*ref[:,:,1])+rng.integers(-150,151,(T,V))
    if j%2:v[:,1:]=(v[:,1:]+v[:,:-1])/2
    # The certified evaluator rechecks the full input and adjacent-vehicle domains.
    return np.clip(v,-P//12,P//12).astype('i4')


def replay(d,a,sol):
    if sol is None:return dict(passed=False)
    l,h,_,slack,inner=bounds(d,a,sol['control_ticks'],coefficients(d,a),sol['state_ticks']);den=8*P**2
    return dict(passed=True,objective=h/den,upper_bound=h/den,lower_bound=l/den,upper_ticks=h,lower_ticks=l,denominator=den,
                minimum_robust_slack_ticks=slack,minimum_certified_inner_radius_ticks=inner,
                upper_source='Rational offline identification, rigorous outward support propagation and an inner physical reach interval; exact dyadic tracking and coordination cost.',
                lower_source='First-stage full-reach support over the two acceleration sign regimes and nonnegative subsequent costs.',
                model_scope='Full control-dependent Koopman matrix-zonotope interval problem with coordinated platoons. Native production QP uses necessary projected safety inequalities.')


def search(d,a,root,model):
    model.Params.TimeLimit=min(300.,model.Params.TimeLimit);rng=np.random.default_rng(480497);iteration=0;best=None;certs=coefficients(d,a)
    def step():
        nonlocal best,iteration
        u=policy(d,a,rng,iteration);l,h,x,_,_=bounds(d,a,u,certs)
        if best is None or h<best:
            best=h
            with (root/'budget-checkpoint.pending').open('wb') as f:np.savez(f,__objective__=h/(8*P**2),control_ticks=u,state_ticks=x)
            (root/'budget-checkpoint.pending').replace(root/'budget-checkpoint.npz')
        iteration+=1;save(root/'algorithm-progress.json',dict(feasible_policies=iteration,upper_ticks=best,lower_ticks=l,time=time.time()))
    def run(when):
        if when=='before':step();return
        while True:step()
    return run
