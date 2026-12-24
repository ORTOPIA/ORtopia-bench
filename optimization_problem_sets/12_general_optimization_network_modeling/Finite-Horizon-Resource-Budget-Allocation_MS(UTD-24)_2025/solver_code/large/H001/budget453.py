"""Full-information resource-budget program with unique time-varying concave rewards."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    n=len(a['revenue']);preferred=a['revenue'].argmax(axis=1)
    loads=a['use'][:,np.arange(n),preferred].sum(axis=1)
    return dict(distinct_revenue_profiles=bool(np.unique(a['revenue'][:,0]).size==n),
                infeasible_all_local_favorites=bool(np.any(loads>a['budget'])),
                bounded_resource_reward_ratio=bool(np.min(a['use'])>.1 and np.min(a['contract'])>.1),
                strictly_concave=bool(np.all(a['curvature']>0)))


def build(env,d,a):
    n,j=a['revenue'].shape;e=n*j;g=len(a['quota']);idx=np.arange(e,dtype='i4')
    group=a['group']
    I=sparse.csr_matrix((np.ones(e),(np.repeat(np.arange(n,dtype='i4'),j),idx)),shape=(n,e))
    local=sparse.csr_matrix((a['contract'].ravel(),(np.repeat(group,j),idx)),shape=(g,e))
    A=sparse.vstack([I,sparse.csr_matrix(a['use'].reshape(3,e)),local],format='csc')
    m=csc_model(env,A,a['revenue'].ravel(),np.full(n+3+g,b'<'),np.r_[np.ones(n),a['budget'],a['quota']],
                np.full(e,b'C'),ub=np.ones(e),maximize=True,qobj=(-a['curvature'].ravel(),(idx,idx)))
    return m,None,lambda x:dict(actions=x.reshape(n,j))


def verify(d,a,s):
    x=s['actions'];loads=(a['use']*x[None,:,:]).sum(axis=(1,2));quota=np.bincount(a['group'],weights=(a['contract']*x).sum(axis=1))
    ok=x.min()>=-1e-6 and np.max(x.sum(axis=1))<=1+1e-6 and np.all(loads<=a['budget']+1e-5) and np.all(quota<=a['quota']+1e-5)
    return dict(passed=bool(ok),objective=float(np.sum(a['revenue']*x-a['curvature']*x*x)))
