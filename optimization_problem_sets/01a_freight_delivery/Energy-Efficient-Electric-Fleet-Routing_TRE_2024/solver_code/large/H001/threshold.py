import rich as b
from rich import *
from scipy.optimize._highspy import _core as cc

def search(best, lower_bound):
    t0=time.time()
    b.s0=dict(np.load(io.BytesIO(base64.b64decode(json.loads((B/'small.json').read_bytes())['npz_base64']))))
    choices=collect(['focus','mid','paths'])
    keys=list(choices);vals=list(choices.values())
    D=np.load(B/'bestB.npz')
    orig={v:tuple(sorted(b.baseline(v)))for v in range(34)}
    selected=np.array([i for i,(v,ns)in enumerate(keys) if orig[v]==ns])
    assert len(selected)==20
    fees=D['fees']/1.e6;pi=D['pi']/1.e6
    cost=np.array([x[0]for x in vals]);rc=np.array([cost[i]-fees[v]-sum(pi[j]for j in ns) for i,(v,ns)in enumerate(keys)])
    idx=[];ptr=[0]
    for v,ns in keys:
     idx.extend(i-1 for i in ns);idx.append(201+v);ptr.append(len(idx))
    M=csc_matrix((np.ones(len(idx)),idx,ptr),shape=(235,len(keys)))
    print('start',len(keys),sum(cost[selected]),np.quantile(rc,[0,.01,.05,.15,.5,.9,1]),flush=True)
    rng=np.random.default_rng(1161)
    for it,(t,limit) in enumerate([(.24,45),(.37,55),(.55,85),(.8,100),(.98,100),(1.22,120),(1.55,160)]):
     use=rc<=t
     use[selected]=True
     pool=np.nonzero(use)[0];g=M[:,pool]
     print(it,len(pool),time.time()-t0,best,flush=True)
     # Pass the feasible routes explicitly and bypass costly column-dominance presolve.
     H=cc._Highs()
     for k,v in [('output_flag',True),('threads',1),('mip_rel_gap',0.00001),('time_limit',float(limit)),('presolve','off')]:H.setOptionValue(k,v)
     H.addRows(235,np.r_[np.ones(201),np.zeros(34)],np.ones(235),0,[0],[],[])
     H.addCols(len(pool),cost[pool],np.zeros(len(pool)),np.ones(len(pool)),g.nnz,g.indptr,g.indices,g.data)
     H.changeColsIntegrality(len(pool),np.arange(len(pool),dtype=np.int32),np.ones(len(pool),dtype=np.uint8))
     try:
      s=cc.HighsSolution();s.col_value=np.isin(pool,selected).astype(float).tolist();s.value_valid=True;H.setSolution(s)
     except Exception as exc:print('warm exception',exc,flush=True)
     H.run();x=H.getSolution()
     if not x.value_valid:continue
     use=pool[np.array(x.col_value)>.5]
     val=sum(cost[use])
     sel=M[:,use];cov=np.asarray(sel.sum(1)).ravel()
     if not(np.all(cov[:201]==1)and np.all(cov[201:]<=1)):continue
     print('new',it,val,best,round(time.time()-t0,1),flush=True)
     if val<best-1.e-6:
      routes=[[]for v in range(34)]
      for i in use:routes[keys[i][0]]=vals[i][1]
      if emit(routes,'inc'+str(it))==0:
       selected=use;best=val
       if best<lower_bound/.99:break
    return best
