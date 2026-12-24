"""Wasserstein delay-CVaR sequencing with patient types and appointment times."""
import gurobipy as gp
import numpy as np




def risks(d,a,order,times):
    z=a['service'];N,I,J=z.shape
    finish=np.zeros(N);before=np.empty((N,I))
    for i,j in enumerate(order):
        before[:,i]=np.maximum(finish,times[i])
        finish=before[:,i]+z[:,i,j]
    return before,finish


def tail(values,beta):
    vals=np.sort(values,axis=0)[::-1];mass=beta*len(vals);k=int(mass)
    return (vals[:k].sum(axis=0)+(mass-k)*vals[k])/mass


def structure(d,a):
    z=a['service'];N,I,J=z.shape
    # Earlier slots have a smaller accumulated delay. Check that an ordinary
    # equally spaced calendar serving the most delay-sensitive types first is
    # feasible. The solver receives neither this order nor appointment times.
    priority=np.argsort(a['tolerance'],kind='stable')
    order=np.repeat(priority,a['type_count'][priority])
    before,finish=risks(d,a,order,np.zeros(I))
    offsets=d['phi']/d['beta']*np.sqrt(np.arange(I))
    baseline=np.floor(np.linspace(0,d['horizon'],I))
    spaced,_=risks(d,a,order,baseline)
    return dict(positive_overtime_for_every_order=bool(np.max(np.sum(z.min(axis=2),axis=1))>d['horizon']),
                observed_service_profiles_distinct=bool(np.unique(z[:,0,0]).size==N),
                zero_spacing_breaks_delay_limit=bool(np.any(tail(before,d['beta'])[1:]+offsets[1:]>a['tolerance'][order[1:]])),
                ordinary_feasible_calendar=bool(np.all(tail(spaced-baseline[None,:],d['beta'])[1:]+offsets[1:]<=a['tolerance'][order[1:]])),
                nontrivial_sequencing=bool(np.all(a['type_count']>0) and J>=3))


def build(env,d,a):
    z=a['service'];N,I,J=z.shape;beta=d['beta'];T=d['horizon']
    m=gp.Model(env=env);m.Params.Method=1
    X=m.addMVar((I,J),vtype='B');Y=m.addMVar(I,vtype='I',ub=T)
    eta=m.addMVar(I,lb=-gp.GRB.INFINITY)
    gamma=m.addMVar((N,I));C=m.addMVar((N,I))
    m.addConstr(X.sum(axis=1)==1);m.addConstr(X.sum(axis=0)==a['type_count']);m.addConstr(Y[1:]>=Y[:-1])
    for i in range(I):
        service=z[:,i,:]@X[i,:]
        m.addConstr(C[:,i]>=Y[i]+service)
        if i:m.addConstr(C[:,i]>=C[:,i-1]+service)
    # These prefix epigraphs give the exact maximum over all suffix sums
    # in each source row. Raising a completion time can only tighten a bound.
    m.addConstr(gamma[:,1:]>=C[:,:-1]);m.addConstr(gamma[:,1:]>=Y[1:])
    m.addConstr(gamma[:,0]>=T);m.addConstr(gamma[:,0]>=C[:,-1]);m.addConstr(gamma>=eta)
    radius=d['phi']*np.arange(1,I)**((d['p']-1)/d['p'])
    m.addConstr((beta-1)*eta[1:]-beta*Y[1:]+gamma[:,1:].sum(axis=0)/N<=beta*(X[1:,:]@a['tolerance'])-radius)
    m.setObjective((1-1/beta)*eta[0]-T+gamma[:,0].sum()/(N*beta))
    nx=I*J;off=nx+2*I
    def read(v):
        types=v[:nx].reshape(I,J)>.5
        if not np.all(types.sum(axis=1)==1):raise ValueError('Invalid appointment type')
        return dict(order=types.argmax(axis=1),times=v[nx:nx+I],eta=v[nx+I:off],gamma0=v[off:off+N*I].reshape(N,I)[:,0])
    return m,None,read


def verify(d,a,s):
    order=s['order'];y=s['times'];eta=s['eta'];g0=s['gamma0'];beta=d['beta'];T=d['horizon'];I=len(y)
    before,finish=risks(d,a,order,y)
    delay=(1-1/beta)*eta-y+np.maximum(before,eta[None,:]).mean(axis=0)/beta
    offsets=d['phi']/beta*np.arange(I)**((d['p']-1)/d['p'])
    tol=2e-5
    ok=(np.array_equal(np.bincount(order,minlength=len(a['type_count'])),a['type_count'])
        and np.max(np.abs(y-np.rint(y)))<=tol and y.min()>=-tol and y.max()<=T+tol and np.min(np.diff(y))>=-tol
        and np.all(delay[1:]+offsets[1:]<=a['tolerance'][order[1:]]+tol) and np.all(g0+tol>=np.maximum(np.maximum(finish,T),eta[0])))
    obj=(1-1/beta)*eta[0]-T+g0.mean()/beta
    return dict(passed=bool(ok),objective=float(obj),schedule_overtime_cvar=float(tail(np.maximum(finish-T,0),beta)))
