"""Individual IPwC linear program, with all ordered group disparity inequalities."""
import numpy as np
from scipy import sparse
from core import csc_model




def scores(a,x):
    group=a['group'];k=int(group.max())+1
    count=np.bincount(group.ravel(),minlength=k)
    matrix=np.c_[x,np.sum(x*a['cost'],axis=1),np.sum(x*a['effect'],axis=1)]
    result=np.zeros((k,5))
    for col in group.T:
        np.add.at(result,col,matrix)
    return result/count[:,None]


def structure(d,a):
    p=a['propensity'];naive=np.eye(3)[p.argmax(axis=1)];views=scores(a,naive)
    return dict(personalized_profits=bool(np.unique(p[:,0]).size==len(p)),
                overlapping_groups=bool(np.all(a['group'][:,0]!=a['group'][:,1])),
                individual_choices_exceed_quotas=bool(np.any(views[:,:3]>a['high'])),
                individual_choices_exceed_budgets=bool(np.any(views[:,3]>a['maxcost'])))


def build(env,d,a):
    n,j=a['propensity'].shape;k=int(a['group'].max())+1;e=n*j;extra=5*k
    group=a['group'];count=np.bincount(group.ravel(),minlength=k)
    rr=[];cc=[];vv=[]
    for member in group.T:
        for h in range(j):
            cols=np.arange(h,e,j,dtype='i4')
            for stat,values in [(h,np.ones(n)),(3,a['cost'][:,h]),(4,a['effect'][:,h])]:
                rr.append((5*member+stat).astype('i4'));cc.append(cols);vv.append(values)
    coefficients=sparse.csr_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(extra,e))
    individuals=sparse.csr_matrix((np.ones(e),(np.repeat(np.arange(n,dtype='i4'),j),np.arange(e,dtype='i4'))),shape=(n,e))
    rng1,rng2=np.where(~np.eye(k,dtype=bool));nr=len(rng1)
    rows=[];cols=[];vals=[];bounds=[]
    for t,factor,threshold in [(h,a['lambda_'][:,:,h],a['margin'][:,:,h]) for h in range(j)]+[(4,a['gamma'],a['allow'])]:
        arow=np.arange(len(bounds)*nr,(len(bounds)+1)*nr)
        rows.extend([arow,arow]);cols.extend([rng1*5+t,rng2*5+t]);vals.extend([np.ones(nr),-factor[rng1,rng2]])
        bounds.append(threshold[rng1,rng2])
    disparity=sparse.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(4*nr,extra))
    lower=np.c_[a['low'],a['mincost']].ravel()
    upper=np.c_[a['high'],a['maxcost']].ravel()
    exposure=sparse.eye(extra,format='csr')[np.flatnonzero(np.tile(np.arange(5),k)!=4)]
    G=sparse.vstack([disparity,exposure,-exposure])
    A=sparse.bmat([[individuals,None],[coefficients,-sparse.diags(np.repeat(count,5))],[None,G]],format='csc')
    rhs=np.r_[np.ones(n),np.zeros(extra),np.concatenate(bounds),upper,-lower]
    sense=np.r_[np.full(n,b'<'),np.full(extra,b'='),np.full(G.shape[0],b'<')]
    model=csc_model(env,A,np.r_[a['propensity'].ravel(),np.zeros(extra)],sense,rhs,np.full(e+extra,b'C'),ub=np.r_[np.ones(e),np.full(extra,4.)],maximize=True)
    return model,None,lambda x:dict(action=x[:e].reshape(n,j))


def verify(d,a,s):
    x=s['action'];y=scores(a,x);tol=1e-5
    abuse=max(float(-x.min()),float(x.max()-1),float(np.max(x.sum(axis=1)-1)),float(np.max(a['low']-y[:,:3])),
              float(np.max(y[:,:3]-a['high'])),float(np.max(a['mincost']-y[:,3])),float(np.max(y[:,3]-a['maxcost'])))
    mask=~np.eye(len(y),dtype=bool)
    for h in range(3):
        residual=y[:,h,None]-a['lambda_'][:,:,h]*y[None,:,h]-a['margin'][:,:,h]
        abuse=max(abuse,float(residual[mask].max()))
    effect=y[:,4,None]-a['gamma']*y[None,:,4]-a['allow']
    abuse=max(abuse,float(effect[mask].max()))
    return dict(passed=bool(abuse<=tol),maximum_residual=abuse,objective=float(np.sum(x*a['propensity'])))
