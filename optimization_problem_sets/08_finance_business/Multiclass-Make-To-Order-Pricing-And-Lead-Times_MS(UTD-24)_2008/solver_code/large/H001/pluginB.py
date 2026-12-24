from pathlib import Path
from fractions import Fraction as F
from copy import deepcopy
import numpy as np
import json, time, random, math

def dump(path,row):
    tmp=path.with_suffix(path.suffix+'.pending')
    tmp.write_text(json.dumps(row,ensure_ascii=False,default=lambda x:x.item(),allow_nan=False)+'\n',encoding='utf8')
    tmp.replace(path)

def snapshot(out,name,**kw):
    tmp=out/(name+'.pending')
    with tmp.open('wb') as f:np.savez_compressed(f,**kw)
    tmp.replace(out/name)

def away(q,upper):
    if q is None:return
    q=F(q);x=float(q)
    if (upper and F(x)<q) or (not upper and F(x)>q):x=math.nextafter(x,math.inf if upper else -math.inf)
    return x

def run(pid,d,a,out,seed,seconds):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    assert d['problem']==pid
    start=time.monotonic();end=start+float(seconds)
    seed=int(seed)%2**63;rng=np.random.default_rng(seed)
    def active():return time.monotonic()<end
    row={}
    def record(lo,hi,**kw):
        if lo is not None and hi is not None and lo>hi:raise ValueError('inverted interval')
        row.update(problem=pid,seed=seed,exact=False,
                   lower=away(lo,False),upper=away(hi,True),
                   exact_lower=None if lo is None else str(lo),
                   exact_upper=None if hi is None else str(hi),metrics=kw)
    if active():
        globals()['_'+pid](d,a,out,seed,rng,active,record,float(seconds))
    return row

def _P0485(d,a,out,seed,rng,active,record,seconds):
    import workload485_market as m
    from workload485_witness import coefficients
    from workload485_hjb import bounds,suggest
    from stockprice_run import npz
    model=m.Market(d,{k:a[k].astype('i8') for k in m.KEYS})
    npz(out/'workload-market-proof.npz',model.solve());del model
    # Witness reads input and proof via / operators. Avoid copying or changing source data.
    class ReadPaths:
        def __truediv__(self,name):
            if name=='data.npz':return _frozen(out,d,a)
            return out/name
    co,_=coefficients(ReadPaths(),d)
    lo=hi=None;count=0;mesh=128
    while active() or not count:
        damp=0 if count%3==0 else (0.15/mesh+0.00012)
        x,u=suggest(co,d['drift_limit'],mesh,tuple(rng.uniform(-damp,damp,size=2)))
        low,high=bounds(co,d['drift_limit'],x,u)
        changed=False
        if lo is None or low>lo:lo=low;dual=(x,u);changed=True
        if hi is None or high<hi:hi=high;primal=(x,u);changed=True
        if changed:
            snapshot(out,'solution.npz',dual_knots=dual[0],dual_controls=dual[1],primal_knots=primal[0],primal_controls=primal[1])
        if changed or count%3==0:record(lo,hi,candidates=count+1,mesh=mesh)
        count+=1
        if count%3==0:mesh=mesh*2 if mesh<65536 else int(rng.integers(90000,262144))

