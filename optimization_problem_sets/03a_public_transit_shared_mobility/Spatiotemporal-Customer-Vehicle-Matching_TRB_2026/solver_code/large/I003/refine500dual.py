"""Multi-resolution continuous matching dual. All groups in a pass use the
same gamma. Scores are compared only after summing all zones of a pass.
No mixing of waiting coefficients across independently chosen group scores.
"""
import math,time,os
from pathlib import Path
import numpy as np
from solve import store
import refine500 as base

def cells(A,L,p,d,scale):
    s=A*L
    # Include every integer knot. Refine near the recurrent states.
    def piece(lo,hi,n):
        return np.linspace(lo,hi,1+int(math.ceil((hi-lo)*n*scale)))
    x=np.unique(np.r_[s,piece(1,3,84),piece(3,6,40),piece(6,9,14),piece(9,15,4),piece(15,24,1)])
    x=x[x>=s]
    ps=base.interp(p,x)
    pl=np.maximum(0.,np.minimum(ps[1:,:-1],ps[:-1,:-1])-2.e-11)
    ph=np.minimum(1.,np.maximum(ps[1:,1:],ps[:-1,1:])+2.e-11)
    del ps
    ds=base.interp(d,x)
    dl=np.maximum(0.,np.minimum(ds[1:,:-1],ds[:-1,:-1])-2.e-11)
    del ds
    # Both endpoints enclose x*p/A, including A<1 on m=3.
    xl=x[:-1,None]/A;xh=x[1:,None]/A
    return x,dl,xl*pl,xh*ph,xl*(1-ph)

def refine(d,tier,fn,end):
    assert tier in ('small','medium','large')
    assert d['dimension']==1 and d['density_grid']=='counts 1 through 24; linear interpolation'
    zones=d['zones'];T=float(d['horizon'])
    m=np.array([s['initial_demand_count'] for s in zones],int)
    e=np.array([s['excess_supply_count'] for s in zones],int)
    y=np.array([8./s['volume_eighths'] for s in zones])
    assert min(m)==3 and set(m)<=set(range(3,7)) and set(e)<=set(range(1,7))
    L=4./min(m);pooled=float(m@y/m.sum()/2)
    A=m/4.;s=A*L;xmin=s+(m-s)*math.exp(-T/L)
    # Full-radius feasible fallback, d<=1/2 and
    # integral x/L dt = A*T + m - x(T).
    elementary=e+2*xmin+A*T*y*L/2
    lower=elementary-1.e-7*T
    upper=elementary+.5*(A*T+m-xmin)+1.e-7*T
    rules={int(i):dict(policy='full') for i in range(len(m))}
    groups=[(int(gap),int(count),np.flatnonzero((m==count)&(e==gap)))
            for gap in sorted(set(e)) for count in sorted(set(m)) if np.any((m==count)&(e==gap))]
    start=time.monotonic()
    reserve=min(65.,max(3.,.035*(end-start)))
    stop=end-reserve
    history=[];best=float(math.fsum(lower));chosen=dict(gamma=0.,scale=0.,prices=0)
    def check():
        if time.monotonic()>=stop:raise TimeoutError
    def record():
        store('matching-dual.json',dict(tau=float(L),rules=rules,lower=lower.tolist(),upper=upper.tolist(),
                      pooled=pooled,choice=chosen,history=history))
    def run(gamma,scale,points):
        nonlocal lower,best,chosen
        tic=time.monotonic()
        candidate=np.full(len(m),np.nan)
        last=None
        for gap,count,ids in groups:
            check()
            if gap!=last:
                p,dt=base.table(gap,max(320,round(960*scale)));last=gap
            arrival=count/4.
            z=cells(arrival,L,p,dt,scale)
            grid=np.unique(y[ids])
            if len(grid)>points:grid=np.geomspace(min(grid),max(grid),points)
            scores=[]
            for yy in grid:
                check()
                w=(1.-gamma)*float(yy)/2+gamma*pooled
                scores.append(base.bound(count,gap,T,L,float(yy),w,p,dt,z))
            # At fixed gamma and pooled average, the discounted waiting
            # coefficient is affine in the inverse volume. Concavity of
            # the infimum of affine objectives gives interpolation from below.
            candidate[ids]=np.interp(y[ids],grid,scores)
            del z
        assert np.isfinite(candidate).all()
        if not np.all(candidate<=upper):
            raise ValueError('inverted complete dual pass')
        score=math.fsum(candidate)
        h=dict(gamma=float(gamma),scale=float(scale),prices=points,score=score,seconds=time.monotonic()-tic)
        history.append(h)
        if score>best:
            best=score;lower=candidate.copy();chosen=h.copy()
        print('complete matching dual',h,'best',best,'primal',math.fsum(upper),flush=True)
        record()
        return h
    try:
        last=None
        for gap,count,ids in groups:
            check()
            if last!=gap:p,dt=base.table(gap,120);last=gap
            cache=[]
            for i in ids:
                check()
                v,rule=base.upper(count,gap,T,L,y[i],p,dt,cache)
                if v<upper[i]:upper[i]=v;rules[int(i)]=rule
        record()
        pilot=[run(g,.5,10)for g in (.55,0.,1.)]
        winner=max(pilot,key=lambda h:h['score'])['gamma']
        # Refine the selected common multiplier first, then check neighbors.
        # Never mix or interpolate scores belonging to different passes.
        for scale,points in [(1.,16),(2.,20),(3.,24),(4.,28)]:
            center=winner
            step=.25/scale
            stage=[]
            for g in dict.fromkeys([center,max(0.,center-step),min(1.,center+step)]):
                check()
                if stage and time.monotonic()+1.15*stage[0]['seconds']>stop:break
                stage.append(run(g,scale,points))
                if math.fsum(upper)-best<=1.e-8:break
                if best>=.991*math.fsum(upper)and scale<4.:break
            winner=max(stage,key=lambda h:h['score'])['gamma']
            if math.fsum(upper)-best<=1.e-8:break
    except TimeoutError:
        print('retaining best fully completed matching pass',chosen,flush=True)
    assert best<=math.fsum(upper)
    record()
    return dict(lower_bound=best,upper_bound=math.fsum(upper),
                method='common waiting multiplier, full-pass dual comparison, both x*p/A endpoints normalized, refined matching storage cells',
                scope='volume-scaled D=1 conditional distance, count interpolation over 1..24')

