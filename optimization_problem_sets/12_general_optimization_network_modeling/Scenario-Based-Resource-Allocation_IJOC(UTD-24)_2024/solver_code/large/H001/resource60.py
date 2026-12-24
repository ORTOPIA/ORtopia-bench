"""Scenario epigraph resource allocation, with coupled cuts over overlapping projects."""
import numpy as np
from scipy import sparse
from core import csc_model




def coefficients(a):
    axis=a['axis'];m=len(axis);zero=np.zeros(m)
    for w,coef,shift in ((axis,zero,zero),(-axis,zero,zero),(a['extra'][0],a['slope'][0],a['delta'][0].sum(axis=1)),
                         (a['extra'][1],-a['slope'][1],a['delta'][1].sum(axis=1))):
        yield w,coef,shift-np.sum(w*a['observed'],axis=1)


def epigraph(a,x,beta):
    local=x[a['ids']]
    return np.maximum.reduce([np.sum(w*local,axis=1)-rate*beta+offset for w,rate,offset in coefficients(a)])


def structure(d,a):
    ids=a['ids'];n=len(a['cost']);axis=a['axis'];reference=np.sum(axis*a['observed'],axis=1)
    # A portfolio concentrated in project i has absolute-deviation cost at
    # least reference.sum() plus its supported slope, less twice the affected
    # references. This is a lower bound for every beta, since two cuts have
    # zero beta slope and the price of beta is positive.
    response=np.bincount(ids.ravel(),weights=axis.ravel(),minlength=n)
    rebates=np.bincount(ids.ravel(),weights=np.repeat(reference,ids.shape[1]),minlength=n)
    lower=reference.sum()+d['budget']*(response-a['benefit'])/a['cost']-2*rebates
    spread=np.full(n,d['budget']/a['cost'].sum())
    feasible=float(epigraph(a,spread,0).sum()-a['benefit']@spread)
    return dict(no_single_project_can_be_optimal=bool(lower.min()>feasible),participation=bool(np.all(response>0)),
                distinct_observations=bool(len(np.unique(a['observed'][:,0]))==len(ids)),opposed_risk_slopes=bool(np.min(a['slope'])>0))


def build(env,d,a):
    ids=a['ids'];m,k=ids.shape;n=len(a['cost'])
    ip=np.arange(0,k*m+1,k,dtype='i4')
    rows=[];rhs=[]
    I=sparse.eye(m,format='csr')
    for w,coef,offset in coefficients(a):
        W=sparse.csr_matrix((w.ravel(),ids.ravel(),ip),shape=(m,n))
        rows.append(sparse.hstack([W,sparse.csr_matrix(-coef[:,None]),-I],format='csr'))
        rhs.append(-offset)
    budget_row=sparse.hstack([sparse.csr_matrix(a['cost'].reshape(1,n)),sparse.csr_matrix((1,m+1))])
    A=sparse.vstack([budget_row,*rows],format='csc')
    c=np.r_[-a['benefit'],d['theta'],np.ones(m)]
    model=csc_model(env,A,c,np.r_[np.array([b'=']),np.full(4*m,b'<')],np.r_[d['budget'],np.concatenate(rhs)],
                    np.full(n+1+m,b'C'),lb=np.r_[np.zeros(n+1),np.full(m,-np.inf)])
    model.Params.Method=1
    return model,None,lambda x:dict(allocation=x[:n],beta=x[n],rho=x[n+1:])


def verify(d,a,s):
    x=s['allocation'];beta=float(s['beta']);rho=s['rho'];minimum=epigraph(a,x,beta)
    violation=max(float(max(0,-x.min(),-beta)),float(np.max(minimum-rho)),abs(a['cost']@x-d['budget'])/max(1,d['budget']))
    return dict(passed=bool(violation<=1e-5),objective=float(-a['benefit']@x+d['theta']*beta+rho.sum()),largest_residual=float(violation))
