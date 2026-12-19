"""P0440 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def pools(labels):
    return sparse.csr_matrix((np.ones(len(labels)), (labels,np.arange(len(labels)))),
                             shape=(int(labels.max())+1,len(labels)))

def verify(d,a,s):
    A,B,Q,C,T,H,F,zc,zb,zt=(s[k] for k in ('wc','wt','q','qc','qt','b','t','cash','bank','trade'))
    U=a['U'];K=a['K']/U;tol=3e-5
    if any(v.shape!=U.shape for v in (A,B,Q,C,T,H,F,zc,zb,zt)):return dict(passed=False)
    A,B,Q,C,T,H,F,zc,zb,zt=(v.astype(float) for v in (A,B,Q,C,T,H,F,zc,zb,zt))
    flags=np.array([zc,zb,zt])
    error=max(0,float(np.max(np.abs(flags-np.rint(flags)))),float(np.max(np.abs(flags.sum(axis=0)-1))))
    def residual(value):
        return float(np.max(value,initial=0))
    def eq(value):return residual(np.abs(value))
    error=max(error,eq(Q-C-T),eq(F-H-B*T),residual(A-B),residual(a['c']-A),residual(B-1),residual(H-F),
              residual(F-Q),residual((1+a['alpha_b']*a.get('shape',1.))*H-1),residual(-np.stack([Q,C,T,H,F,flags[0],flags[1],flags[2]])),residual(Q-1))
    if error>tol:return dict(passed=False)
    # Normalized demand survival. A unit exponent recovers the uniform
    # law on the registered instance. New draws use market-specific powers.
    exponent=a.get('shape',1.)
    def survival(x):
        return np.power(np.clip(1.-x,0.,1.),exponent)
    def integral(x):
        return (1.-np.power(np.clip(1.-x,0.,1.),exponent+1.))/(exponent+1.)
    recovery=integral(H)
    recover=(1-a['alpha_b'])*recovery+a['alpha_b']*H*survival(H)
    marginal=survival(H)-a['alpha_b']*H*exponent*np.power(np.clip(1.-H,0.,1.),exponent-1.)
    for mask,items,ineq in [(zc>.5,(A-survival(Q),T,F),A*Q-K),(zb>.5,(T,F-H,A*Q-K-recover,survival(Q)*marginal-A*survival(H)),A-B*marginal),
                            (zt>.5,(B*marginal-A,A*C-K-recover,B*survival(F)-survival(Q)),np.zeros_like(Q))]:
        error=max(error,residual(ineq[mask]),*(eq(x[mask]) for x in items))
    stock=pools(a['warehouse'])@(U*Q)
    credit=pools(a['portfolio'])@(U*(F-H))
    ok=error<=tol and np.all(stock<=a['stocks']*(1+1e-6)+tol) and np.all(credit<=a['lines']*(1+1e-6)+tol)
    delta=F-H
    payoff=U*(-a['c']*Q+A*C+(1-a['alpha_t'])*(integral(F)-recovery)+a['alpha_t']*delta*survival(F))
    return dict(passed=bool(ok),maximum_response_residual=error,objective=float(payoff.sum()))
