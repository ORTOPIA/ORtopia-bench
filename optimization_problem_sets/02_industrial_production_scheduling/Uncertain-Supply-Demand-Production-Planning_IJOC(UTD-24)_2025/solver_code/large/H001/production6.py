"""Decision-dependent uncertain demand and yield, using all production-level patterns."""
import gurobipy as gp
import numpy as np




def structure(d,a):
    n=len(a['price'])
    return dict(full_configuration_set=bool(len(np.unique(a['pattern'],axis=0))==2**a['cost'].shape[1]),
                conflicting_production_capacity=bool(np.all(a['threshold'].sum(axis=0)>a['budget'])),
                heterogeneous_scenario_distributions=bool(np.unique(a['demand'][:,0,0]).size==n and np.all(np.ptp(a['yield_rate'],axis=2)>0)),
                positive_salvage_discount=bool(np.all((a['discount']>0)&(a['discount']<a['price']))))


def build(env,d,a):
    n,D,h=a['demand'].shape;f=a['cost'].shape[1]
    m=gp.Model(env=env);m.Params.Method=1
    x=m.addMVar((n,f),ub=a['maximum'])
    high=m.addMVar((n,f),vtype='B')
    dist=m.addMVar((n,D),vtype='B')
    z=m.addMVar((n,D,h));w=m.addMVar((n,D,h),ub=a['demand']);o=m.addMVar((n,D,h))
    mu=m.addMVar((n,D,h));rho=m.addMVar((n,D,h))
    # The other production-level indicator is 1-high. At the shared cutoff
    # either regime remains admissible, exactly as in the two closed intervals.
    m.addConstr(x.sum(axis=0)<=a['budget'])
    m.addConstr(x>=high*a['threshold'])
    m.addConstr(x<=a['threshold']+(a['maximum']-a['threshold'])*high)
    m.addConstr(dist.sum(axis=1)==1)
    for j,pat in enumerate(a['pattern']):
        fitted=((2*pat-1)*high).sum(axis=1)+int(f-pat.sum())
        m.addConstr(fitted>=f*dist[:,j])
    mix=sum(a['yield_rate'][:,:,:,i]*x[:,i].reshape((n,1,1)) for i in range(f))
    m.addConstr(z==mix);m.addConstr(w+o==z)
    state=dist.reshape((n,D,1))
    limit=np.sum(a['yield_rate']*a['maximum'][:,None,None,:],axis=3)
    for product,volume,upper in [(mu,w,a['demand']),(rho,o,limit)]:
        m.addConstr(product<=volume)
        m.addConstr(product<=upper*state)
        m.addConstr(product>=volume-upper*(1-state))
    obj=(a['prob']*(a['price'][:,None,None]*mu+a['discount'][:,None,None]*rho)).sum()-(a['cost']*x).sum()
    m.setObjective(obj,gp.GRB.MAXIMIZE)
    nx=n*f;enddist=2*nx+n*D;span=n*D*h
    def read(v):
        selected=v[2*nx:enddist].reshape(n,D)>.5
        if not np.all(selected.sum(axis=1)==1):raise ValueError('Invalid distribution selection')
        return dict(production=v[:nx].reshape(n,f),high=v[nx:2*nx].reshape(n,f)>.5,chosen=selected.argmax(axis=1).astype('i1'),
                    sales=v[enddist+span:enddist+2*span].reshape(n,D,h))
    return m,None,read


def verify(d,a,s):
    x=s['production'];high=s['high'];selected=s['chosen'];w=s['sales'];tol=1e-5
    z=np.sum(a['yield_rate']*x[:,None,None,:],axis=3);o=z-w
    p=np.arange(len(x));pr=a['prob'][p,selected]
    ok=(np.all(x+tol>=high*a['threshold']) and np.all(x<=np.where(high,a['maximum'],a['threshold'])+tol)
        and np.all(x.sum(axis=0)<=a['budget']+tol) and np.array_equal(high.astype('i1'),a['pattern'][selected])
        and np.min(w)>=-tol and np.all(w<=a['demand']+tol) and np.min(o)>=-tol)
    revenue=np.sum(pr*(a['price'][:,None]*w[p,selected]+a['discount'][:,None]*o[p,selected]))
    return dict(passed=bool(ok),objective=float(revenue-np.sum(a['cost']*x)))
