"""Numerical restricted-master LP for column guidance, and warm-started set packing.
No output of this module is an upper bound on the original routing problem.
"""
import numpy as np,time
from scipy.optimize._highspy._core import _Highs,HighsStatus
from scipy.sparse import vstack,hstack,csc_matrix

def setting(h,k,v):
    if h.setOptionValue(k,v)!=HighsStatus.kOk:raise RuntimeError((k,v))
def master(num,fleet,integer=False):
    h=_Highs()
    for k,v in [('output_flag',False),('threads',1),('parallel','off')]:setting(h,k,v)
    if not integer:
        for k,v in [('solver','simplex'),('simplex_strategy',4),('presolve','off')]:setting(h,k,v)
    b=np.ones(num+1);b[-1]=fleet
    a=np.full(num+1,-np.inf);a[-1]=fleet
    assert h.addRows(num+1,a,b,0,np.zeros(num+2,np.int32),np.empty(0,np.int32),np.empty(0,float))==HighsStatus.kOk
    return h
def addcols(h,req,val,binary=False):
    m=len(val)
    if not m:return
    R=vstack([req,np.ones((1,m))],format='csc')
    assert h.addCols(m,-val,np.zeros(m),np.full(m,1. if binary else np.inf),R.nnz,
                     R.indptr.astype(np.int32,copy=False),R.indices.astype(np.int32,copy=False),R.data)==HighsStatus.kOk
def largest(x,k):
    if k>=len(x):return np.arange(len(x),dtype=np.int64)
    return np.argpartition(-x,k-1)[:k]
def price_all(req,val,cur,bval,initial,anchor,seconds,rng):
    # All known columns are eligible. Start sparsely, reuse the primal basis,
    # and scan ALL route reduced gains at each iteration.
    t0=time.monotonic()
    h=master(req.shape[0],len(bval))
    addcols(h,cur,bval)
    active=np.zeros(len(val),bool)
    selected=[]
    pi=initial.copy();fleet=0.;quality=np.nan;positive=np.zeros(len(val));maxgain=np.nan
    score=val-req.T@pi
    for it in range(80):
        left=seconds-(time.monotonic()-t0)
        if left<=0:break
        if it:score[active]=-np.inf
        ids=np.where(score>1.e-6)[0] if it else np.arange(len(score))
        if not len(ids):break
        best=ids[largest(score[ids],150 if it else 350)]
        # Diversify against degeneracy by admitting one route per anchor plus
        # promising alternative columns on the anchors that have high violations.
        pick=ids[largest(score[ids]+rng.random(len(ids))*.0001,min(len(ids),4500))]
        pick=pick[np.argsort(-score[pick])]
        split=np.unique(anchor[pick],return_index=True)[1]
        batch=np.unique(np.r_[best,pick[split]])
        addcols(h,req[:,batch],val[batch])
        active[batch]=True;selected.extend(batch.tolist())
        setting(h,'time_limit',h.getRunTime()+max(.1,left))
        h.run()
        if h.modelStatusToString(h.getModelStatus())!='Optimal':break
        sol=h.getSolution()
        dual=-np.asarray(sol.row_dual)
        pi=np.maximum(0,dual[:-1]);fleet=dual[-1]
        quality=-h.getObjectiveValue()
        positive[np.array(selected)]=np.asarray(sol.col_value)[len(bval):]
        score=val-req.T@pi-fleet
        maxgain=float(score.max())
        if maxgain<1e-6:break
    print('pricing: restricted LP only',round(quality,6),'columns',len(selected),'iterations',it+1,
          'highest library reduced gain',round(maxgain,6),'time',round(time.monotonic()-t0,3),flush=True)
    return pi,float(fleet),positive,float(quality),float(maxgain)
def direct_mip(req,val,cur,bval,limit,seed,replace_cap):
    # Keep all incumbent routes in the model; every other column is independent
    # of a particular vehicle label. A lower bound on unchanged vehicles can
    # restrict the active neighborhood without changing feasibility of outputs.
    t0=time.monotonic()
    size=len(bval);h=master(req.shape[0],size,True)
    addcols(h,cur,bval,True);addcols(h,req,val,True)
    if replace_cap<size:
        assert h.addRow(float(size-replace_cap),np.inf,size,np.arange(size,dtype=np.int32),np.ones(size))==HighsStatus.kOk
    count=size+len(val);allids=np.arange(count,dtype=np.int32)
    assert h.changeColsIntegrality(count,allids,np.ones(count,np.uint8))==HighsStatus.kOk
    assert h.setSolution(count,allids,np.r_[np.ones(size),np.zeros(len(val))])==HighsStatus.kOk
    for k,v in [('random_seed',int(seed)),('mip_rel_gap',1.e-6),('time_limit',float(max(.08,limit-(time.monotonic()-t0))))]:setting(h,k,v)
    h.run();solution=h.getSolution()
    x=np.asarray(solution.col_value)
    if not solution.value_valid or len(x)!=count:return None
    return np.flatnonzero(x>.5) if (x>.5).sum()==size else None

