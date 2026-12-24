"""Driver-menu MNL with exposure five, linked choice probabilities and collision cuts."""
import numpy as np
import gurobipy as gp
from scipy import sparse
from core import csc_model
def structure(d,a):
    u=a['utility'];top=np.argmax(u,axis=1);count=np.bincount(top,minlength=u.shape[1])
    return dict(exposure_five=d['a']==5,competes_for_same_favorite=int(count.max())>d['a'],nonzero_decline=bool(np.all(a['decline']>0)),heterogeneous_utility=bool(np.all(np.ptp(u,axis=1)>0)))
def build(env,d,data):
    u=data['utility'].astype(float);dec=data['decline'];n,m=u.shape;e=n*m
    # x: offers; p: mutually exclusive choice probabilities; v: reciprocal
    # menu denominators; t: order-level union probability upper estimates.
    I=sparse.eye(e,format='csr'); idd=sparse.eye(n,format='csr'); ido=sparse.eye(m,format='csr')
    ii=np.repeat(np.arange(n,dtype='i4'),m);jj=np.tile(np.arange(m,dtype='i4'),n);ix=np.arange(e,dtype='i4')
    C=sparse.csr_matrix((np.ones(e),(ii,ix)),shape=(n,e));O=sparse.csr_matrix((np.ones(e),(jj,ix)),shape=(m,e))
    U=sparse.csr_matrix((u.ravel(),(ix,ii)),shape=(e,n));mx=(u/(dec[:,None]+u)).ravel()
    # p = u*v*x. The third envelope row uses the unconditional max for u*v.
    BIG=(u/dec[:,None]).ravel()
    A=sparse.bmat([[C,None,None,None],[O,None,None,None],[None,C,sparse.diags(dec),None],
       [-sparse.diags(mx),I,None,None],[None,I,-U,None],[sparse.diags(BIG),-I,U,None],[None,-O,None,ido]],format='csc')
    rhs=np.r_[np.full(n,d['b']),np.full(m,d['a']),np.ones(n),np.zeros(2*e),BIG,np.zeros(m)]
    sense=np.r_[np.full(n+m,b'<'),np.full(n,b'='),np.full(3*e+m,b'<')]
    model=csc_model(env,A,np.r_[np.zeros(2*e+n),np.ones(m)],sense,rhs,np.r_[np.full(e,b'B'),np.full(e+n+m,b'C')],np.r_[np.ones(e),mx,1/dec,np.ones(m)],maximize=True)
    vs=model.getVars();xs=vs[:e];ts=vs[-m:];model.Params.LazyConstraints=1
    def cut(mod,where):
        if where!=gp.GRB.Callback.MIPSOL:return
        try:
            chosen=np.asarray(mod.cbGetSolution(xs)).reshape(n,m)>.5
            rowval=dec+(u*chosen).sum(axis=1)
            prob=(u/rowval[:,None])*chosen
            exact=-np.expm1(np.log1p(-prob).sum(axis=0));z=np.array(mod.cbGetSolution(ts))
            if z.sum()<=exact.sum()+1e-7:return
            # Changing one driver's displayed set changes expected total distinct matches by <=1.
            # Sum symmetric differences against every altered driver, or removals for full menus.
            # For partial menus include changes to previously absent offers through the menu count.
            # Use one lazily declared linear cut on t with constant and signed x terms.
            lens=chosen.sum(axis=1); partial=lens<d['b']
            coeffs=np.where(chosen,1.,0.);coeffs[partial]=np.where(chosen[partial],1.,-1.)
            # When partial, symmetric difference contributes len(S) - selected(old) + selected(new).
            nz=np.flatnonzero(coeffs.ravel());lhs=gp.LinExpr(coeffs.ravel()[nz].tolist(),[xs[k] for k in nz])
            mod.cbLazy(gp.quicksum(ts)+lhs<=float(exact.sum()+lens.sum()+1e-9))
        except Exception as exc:mod._callback_error=repr(exc);mod.terminate()
    return model,cut,lambda x:dict(offers=np.flatnonzero(x[:e]>.5).astype('i4'))
def verify(d,data,s):
    u=data['utility'];n,m=u.shape;idx=s['offers'];i,j=np.divmod(idx,m);q=u[i,j].astype(float)
    totals=data['decline']+np.bincount(i,weights=q,minlength=n);p=q/totals[i]
    value=-np.expm1(np.bincount(j,weights=np.log1p(-p),minlength=m)).sum()
    return dict(passed=bool(np.all(np.bincount(i,minlength=n)<=d['b']) and np.all(np.bincount(j,minlength=m)<=d['a']) and len(np.unique(idx))==len(idx)),objective=float(value))
