import math,time,heapq
import numpy as np
from scipy.special import expit

KEYS=('shift','switch','bias','x1','x2','x3','sensitivity')
ENDS=(88,130,160,185,212,235,256)
def bands(h,sl):
    s,k,b,x,y,z,w=[h[v][sl].astype('i4') for v in KEYS];N=len(s)
    fr=np.empty((N,len(ENDS),4),'i2');e=np.empty((N,len(ENDS)),'i2')
    for j,v in enumerate(ENDS):
        e[:,j]=v+(s if j<len(ENDS)-1 else 0)
        fr[:,j,0]=np.clip(38+b-3*j-w*np.maximum(0,j-k+1),-49,49)
        fr[:,j,1]=x+(j-3)*2;fr[:,j,2]=y+((j*j+1)%7)-3;fr[:,j,3]=z+((2*j+1)%5)-2
    return e,fr


def go(d,a,end):
    T=d['periods'];T0=d['exploration_periods'];K=d['mle_cap'];R=d['ridge']
    assert R==400 and d['gamma']=='1/2' and d['dimension']==4
    assert d['theta_scale']==d['feature_scale']==64
    assert max(abs(a['x1']))<=13 and max(abs(a['x2']))<=12 and max(abs(a['x3']))<=11
    tau=np.array(d['unknown_theta_ticks'],int)
    def rev(sl):
        e,f=bands(a,sl)
        assert np.max(np.sum(f.astype('i4')**2,axis=2))<=4096
        return e/256.,expit((f@tau)/4096)
    pr,prob=rev(slice(0,T0))
    pilot=float((np.diff(pr**2,prepend=0.,axis=1)*prob).sum())/2
    pr,prob=rev(slice(T0,T))
    reward=pr*prob
    del pr,prob
    oracle=pilot+reward.max(axis=1).sum()
    # Exact score comparisons can be grouped by four static parameters.
    # The three feature offsets cancel in differences. Their uncertainty
    # in the level is kept in every box.
    ids=np.column_stack([a[k][T0:] for k in ('shift','switch','bias','sensitivity')])
    groups,index=np.unique(ids,axis=0,return_inverse=True)
    index=index.reshape(-1).astype('i4')
    h={k:v for k,v in zip(('shift','switch','bias','sensitivity'),groups.T)}
    for k in ('x1','x2','x3'):h[k]=np.zeros(len(groups),dtype='i4')
    price,feat=bands(h,slice(None))
    price=price/256.
    f=feat.astype(float)/64.
    base=f[:,:,0]
    offs=f[0,:,1:]
    assert np.all(f[:,:,1:]==offs)
    p0=price[:,:,None]
    p1=price[:,None,:]
    delta=base[:,None,:]-base[:,:,None]
    dd=offs[None,:,:]-offs[:,None,:]
    dn=np.linalg.norm(dd,axis=2)
    diff=np.hypot(delta,dn)
    penalty=.5*diff/math.sqrt(R)+1.e-11
    spread=np.array((13.,12.,11.))/64.
    norm=np.linalg.norm(abs(offs)+spread,axis=1)
    powers=np.left_shift(1,np.arange(7)).astype('u1')
    count=T-T0
    block=640
    starts=np.arange(0,count,block)
    low=reward.min(axis=1)
    baseline=np.add.reduceat(low,starts)
    # First-price score at theta=0 with zero bonus selects the highest
    # price; use it as a benchmark to prioritize subdivisions only.
    ref=np.add.reduceat(reward[:,6],starts)
    sorted_idx=np.argsort(reward,axis=1)
    ranks=powers[sorted_idx].T.copy()
    values=np.take_along_axis(reward,sorted_idx,axis=1).T.copy()

    def classify(lo,hi,witness=False):
        minabs=np.maximum(0,np.maximum(lo,-hi))
        if minabs@minabs>4.+1.e-12:return None
        reach=np.sqrt(np.maximum(0,4.-minabs@minabs+minabs**2)+1.e-13)
        lo=np.maximum(lo,-reach)
        hi=np.minimum(hi,reach)
        radius=math.sqrt(max(0.,4.-minabs[0]**2)+1.e-13)
        mid=(hi[1:]+lo[1:])*.5
        gap=(hi[1:]-lo[1:])*.5
        shift=spread@np.maximum(abs(lo[1:]),abs(hi[1:]))
        x0=np.maximum(offs@mid-abs(offs)@gap-shift,-norm*radius)
        x1=np.minimum(offs@mid+abs(offs)@gap+shift,norm*radius)
        L=np.maximum(-2.,np.minimum(base*lo[0],base*hi[0])+x0)-1.e-12
        U=np.minimum(2.,np.maximum(base*lo[0],base*hi[0])+x1)+1.e-12
        dc=np.maximum(dd@mid-abs(dd)@gap,-dn*radius)
        D=np.exp(np.minimum(delta*lo[0],delta*hi[0])+dc-1.e-12)
        A=(p1-p0-penalty)*D
        B=p1*D-p0-penalty*(1.+D)
        small=np.exp(L)[:,:,None]
        big=np.exp(U)[:,:,None]
        better=((A*small+B)*small>penalty)&((A*big+B)*big>penalty)
        allowed=~np.any(better,axis=2)
        code=(allowed.astype('u1')@powers)
        if np.any(code==0):
            # A box whose intersection with the ball is empty needs no
            # exclusion test. Falling back to all choices is conservative.
            code[code==0]=127
        col=code[index]
        worst=values[-1].copy()
        for r in range(5,-1,-1):
            np.copyto(worst,values[r],where=(ranks[r]&col)!=0)
        if witness:np.minimum(working,worst,out=working)
        return np.add.reduceat(worst,starts)

    # Exact DP relaxation over a block's first fit. At most K exceptional
    # blocks may contain a subsequent fit; relaxation allows a fresh
    # choice of the whole block at each such switch.
    def dynamic(rows):
        # State jump budget, label at start of block. Each transition
        # may stay with the same label, switch before the block, or spend
        # a change inside it and pay the independent baseline for it.
        nr=len(rows)
        prev=np.zeros((K+1,nr))
        for j,basecost in enumerate(baseline):
            fresh=prev+rows[:,j]
            # If the switch happens inside, the first part may also use
            # the preceding label: min prior cost over all labels suffices.
            fresh[1:]=np.minimum(fresh[1:],prev.min(axis=1)[:-1,None]+basecost)
            prev=fresh
        # Switching strictly at the boundary is included in this
        # relaxation as a whole-block replacement too.
        return float(prev.min())

    lower=-math.inf
    leaves={}
    def add(lo,hi,parent=None):
        y=classify(lo,hi)
        if y is None:return
        if parent is not None:y=np.maximum(y,parent)
        key=tuple(lo)+tuple(hi)
        leaves[key]=y
    working=np.full(count,np.inf)
    for q in range(32):
        classify(np.array([-2.+q/8,-2.,-2.,-2.]),np.array([-2.+(q+1)/8,2.,2.,2.]),True)
    baseline=np.add.reduceat(working,starts)
    add(np.full(4,-2.),np.full(4,2.))
    splits=0
    while True:
        keys=list(leaves)
        rows=np.stack([leaves[k] for k in keys])
        l=dynamic(rows)+pilot-1.e-3
        if l>lower:
            lower=l
        if time.monotonic()+18>end or splits>=11200:break
        floor=rows.min(axis=0)
        near=np.maximum(0.,np.minimum(ref-floor,.085*block))
        priority=((rows<=floor+.02*near+1.e-10)*near).sum(axis=1)
        # Discarding a box is never used for certification: every
        # iteration retains a complete cover at the current resolution.
        batch=min(len(keys),96)
        pick=np.argsort(-priority,kind='stable')[:batch]
        progress=False
        for i in pick:
            if time.monotonic()+18>end:break
            key=keys[i]
            lo=np.array(key[:4]);hi=np.array(key[4:])
            j=int(np.argmax((hi-lo)*np.array([4.,1.25,1.,1.])))
            if hi[j]-lo[j]<1.e-5:continue
            split=.5*(lo[j]+hi[j])
            u=hi.copy();u[j]=split
            v=lo.copy();v[j]=split
            parent=leaves.pop(key)
            add(lo,u,parent);add(v,hi,parent)
            splits+=1;progress=True
        if not progress:break
    assert 0<lower<=oracle<T
    return lower
