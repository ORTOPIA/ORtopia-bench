"""Sampling-ASP with shared integer appointments and heterogeneous service histories."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    h,n=a['service'].shape
    return dict(distinct_histories=bool(len(np.unique(a['service'],axis=0))==h),
                no_injected_upper_paths=bool(not np.any(np.all(a['service']==a['maximum'],axis=1))),
                varying_processing=bool(np.all(np.ptp(a['service'],axis=0)>0)))


def build(env,d,a):
    p=a['service'];h,n=p.shape;z=n*h
    # At a minimizer A[j+1] cannot exceed every scenario completion at j:
    # shifting the excess common gap out of the entire suffix lowers idle cost
    # and preserves all future increments. Induction gives the prefix bounds.
    # Clipping negative appointments to zero does not delay any job.
    horizon=a['maximum'].cumsum().astype(float)
    # x consists of A_2..A_(n+1), waiting W, idle I, and complementarity flags.
    D=sparse.diags([np.ones(n),-np.ones(n-1)],[0,-1],shape=(n,n),format='csr')
    AD=sparse.kron(np.ones((h,1)),D,format='csr')
    W=sparse.kron(sparse.eye(h),D,format='csr')
    E=sparse.eye(z,format='csr');M=sparse.diags(np.tile(horizon,h))
    A=sparse.bmat([[AD,W,-E,None],[None,E,None,-M],[None,None,E,M]],format='csc')
    rhs=np.r_[p.ravel(),np.zeros(z),np.tile(horizon,h)]
    dose=np.r_[np.zeros(n),np.tile(a['late']/h,h),np.tile(a['idle']/h,h),np.zeros(z)]
    types=np.r_[np.full(n,b'I'),np.full(2*z,b'C'),np.full(z,b'B')]
    ub=np.r_[horizon,np.tile(horizon,h),np.tile(horizon,h),np.ones(z)]
    model=csc_model(env,A,dose,np.r_[np.full(z,b'='),np.full(2*z,b'<')],rhs,types,ub=ub)
    return model,None,lambda x:dict(appointments=np.r_[0,x[:n]])


def verify(d,a,s):
    t=s['appointments'];p=a['service'];h,n=p.shape;c=np.zeros(h);value=np.zeros(h)
    for j in range(n):
        c=np.maximum(t[j],c)+p[:,j]
        diff=c-t[j+1]
        value+=a['late'][j]*np.maximum(diff,0)+a['idle'][j]*np.maximum(-diff,0)
    return dict(passed=bool(t[0]==0 and np.max(np.abs(t-np.rint(t)))<=1e-5 and np.all(np.isfinite(value))),objective=float(value.mean()))
