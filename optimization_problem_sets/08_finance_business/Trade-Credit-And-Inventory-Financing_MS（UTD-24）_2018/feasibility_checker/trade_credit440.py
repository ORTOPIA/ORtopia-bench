"""P0440 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def pools(labels):
    return sparse.csr_matrix((np.ones(len(labels)), (labels,np.arange(len(labels)))),
                             shape=(int(labels.max())+1,len(labels)))

def verify(d,a,s):
    A,B,Q,C,T,H,F,zc,zb,zt=(s[k] for k in ('wc','wt','q','qc','qt','b','t','cash','bank','trade'))
    U=a['U'];K=a['K']/U;tol=3e-5
    flags=np.array([zc,zb,zt])
    error=max(0,float(np.max(np.abs(flags-np.rint(flags)))),float(np.max(np.abs(flags.sum(axis=0)-1))))
    def residual(value):
        return float(np.max(value,initial=0))
    def eq(value):return residual(np.abs(value))
    error=max(error,eq(Q-C-T),eq(F-H-B*T),residual(A-B),residual(a['c']-A),residual(B-1),residual(H-F),
              residual(F-Q),residual((1+a['alpha_b'])*H-1),residual(-np.stack([Q,C,T,H,F,flags[0],flags[1],flags[2]])),residual(Q-1))
    recover=H-.5*(1+a['alpha_b'])*H*H; marginal=1-(1+a['alpha_b'])*H
    for mask,items,ineq in [(zc>.5,(Q+A-1,T,F),A*Q-K),(zb>.5,(T,F-H,A*Q-K-recover,(1-Q)*marginal-A*(1-H)),A-B*marginal),
                            (zt>.5,(B*marginal-A,A*C-K-recover,B*(1-F)+Q-1),np.zeros_like(Q))]:
        error=max(error,residual(ineq[mask]),*(eq(x[mask]) for x in items))
    stock=pools(a['warehouse'])@(U*Q)
    credit=pools(a['portfolio'])@(U*(F-H))
    ok=error<=tol and np.all(stock<=a['stocks']*(1+1e-6)+tol) and np.all(credit<=a['lines']*(1+1e-6)+tol)
    delta=F-H
    payoff=U*(-a['c']*Q+A*C+(1-a['alpha_t'])*delta**2/2+delta*(1-F))
    return dict(passed=bool(ok),maximum_response_residual=error,objective=float(payoff.sum()))
