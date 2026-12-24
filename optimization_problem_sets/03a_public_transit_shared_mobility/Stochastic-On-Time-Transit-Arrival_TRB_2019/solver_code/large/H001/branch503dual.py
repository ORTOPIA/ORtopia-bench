"""70-minute continuous transit alternative. Requires the sibling branch503.py.
Recompute both bounds at one finer resolution, never use a simulation mean.
"""
from pathlib import Path
import importlib.util,time
import numpy as np
from solve import store

spec=importlib.util.spec_from_file_location('_transit503_bonus',Path(__file__).with_name('branch503.py'))
bonus=importlib.util.module_from_spec(spec)
spec.loader.exec_module(bonus)
orig=bonus.orig
cache={}
def upper_recipe(tab):
    key=id(tab)
    if key not in cache:
        n,order,lim,beams,alpha=tab
        vals=[]
        for s,ids in order.items():
            l=lim[s]+1;coeff=[]
            for i in ids:
                q=np.ones(l)
                for j in ids:
                    if i!=j:q*=n[j]-np.arange(l)
                coeff.append((i,s^(1<<i),q.astype('f4')[:,None]))
            vals.append((s,l,coeff))
        cache[key]=(tab,vals,float(np.prod(n)),int(max(n)))
    return cache[key][1:]
def upper_row(grid,vals,total):
    # Unnormalized recurrence exactly as for the lower certificate,
    # with integer knots and a positive trapezoid at each child.
    U={}
    for s,l,coeff in vals:
        F=None
        for i,sub,q in coeff:
            if not sub:
                F=grid[i][:l]
            else:
                z=grid[i][:l]*q
                np.maximum(z,U[sub][:l],out=z)
                if F is None:F=z
                else:F+=z
        if s==15:
            F[0]*=.5;F[-1]*=.5
            return np.sum(F,axis=0,dtype=float)/total
        v=np.empty(F.shape,'f4')
        np.add(F[1:],F[:-1],out=v[:-1])
        np.cumsum(v[-2::-1],axis=0,out=v[-2::-1])
        v[:-1]*=.5;v[-1]=0.
        U[s]=v
def combined(B,tab,upper,small):
    if not upper or not small:return bonus.fast(B,tab,upper,small)
    vals,total,mx=upper_recipe(tab)
    rows,t=B[0].shape
    answer=np.zeros_like(B[0]);grid=[]
    for b in B:
        x=np.zeros((rows,mx+t),dtype='f4')
        x[:,mx:]=b
        grid.append(np.lib.stride_tricks.sliding_window_view(x,t,axis=1)[:,::-1,:])
    for j in range(rows):
        answer[j]=upper_row([g[j]for g in grid],vals,total)
    return answer,()
orig.bell=combined
def selfcheck():
    bonus.selfcheck()
    rng=np.random.default_rng(50326)
    for w,D,t in [((6,4,3,6),8,111),((9,5,9,6),18,201),((3,3,3,3),26,97),((8,5,4,7),26,332)]:
        B=[rng.random((3,t))for _ in w]
        tab=orig.profile(w,D)
        a,_=combined(B,tab,True,True);b=bonus.baseline(B,tab,True,False)
        assert np.max(abs(a-b))<2.e-6 and np.all(a>=0.)
def go(d,a,end):
    selfcheck()
    assert d['lines_per_station']==4 and d['deadline_denominator']==2 and a['short'].min()>=1
    code=orig.compress(a);D=26
    t=time.monotonic()
    lo=orig.compute(d,a,D,code,False,end-25)-2.e-9
    assert 0<=lo<=1
    record=dict(D=D,lower=lo,lower_seconds=time.monotonic()-t)
    store('continuous_transit.json',[record])
    result=dict(lower_bound=lo,method='continuous adaptive 15-subset Bellman lower envelope at D=26')
    try:
        hi=orig.compute(d,a,D,code,True,end-17)+2.e-9
    except TimeoutError:
        return result
    assert lo<=hi<=1.
    record.update(upper=hi,seconds=time.monotonic()-t)
    store('continuous_transit.json',[record])
    result.update(upper_bound=hi,method='continuous adaptive 15-subset lower and upper Bellman envelopes at D=26, exact product rescaling')
    return result

