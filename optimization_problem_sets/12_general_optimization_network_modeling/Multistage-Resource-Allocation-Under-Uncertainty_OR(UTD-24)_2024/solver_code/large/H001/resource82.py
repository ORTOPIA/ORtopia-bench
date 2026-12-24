"""Non-recombining history-dependent inventory allocation with common ordering capacity."""
import gurobipy as gp
import numpy as np




def masses(T,branch):
    p=np.ones(2**T-1)
    for t in range(T-1):
        h=np.arange(2**t-1,2**(t+1)-1);p[2*h+1]=p[h]*branch[h];p[2*h+2]=p[h]*(1-branch[h])
    return p


def structure(d,a):
    n=len(a['demand']);p=masses(d['stages'],a['branch']);i=2**(d['stages']-2)-1
    unique_laws=len(np.unique(a['branch'][i:]))
    return dict(history_specific_prices=bool(len(np.unique(a['regular_price'],axis=0))==n),
                divergent_conditional_laws=bool(unique_laws==len(a['branch'])-i and unique_laws>=2),
                shared_order_capacity_binds_for_some_demands=bool(np.any(a['demand'].sum(axis=1)>a['capacity']) and np.any(a['demand'].sum(axis=1)<a['capacity'])),
                finite_probability_tree=bool(p.min()>0 and np.isclose(p[n//2:].sum(),1)),
                complete_recourse=bool(a['demand'].min()>=0 and a['stock_limit'].min()>0 and np.all(a['initial']<=a['stock_limit'])))


def build(env,d,a):
    n,k=a['demand'].shape;parent=np.arange(n-1)//2;p=masses(d['stages'],a['branch'])[:,None]
    m=gp.Model(env=env);m.Params.Method=1
    inventory=m.addMVar((n,k),ub=a['stock_limit'],obj=p*a['holding'])
    regular=m.addMVar((n,k),vtype='I',ub=np.broadcast_to(a['capacity'][:,None],(n,k)),obj=p*a['regular_price'])
    emergency=m.addMVar((n,k),vtype='I',ub=a['demand']+a['stock_limit'],obj=p*a['emergency_price'])
    net=inventory-regular-emergency
    m.addConstr(net[0]==a['initial']-a['demand'][0]);m.addConstr(net[1:]-inventory[parent]==-a['demand'][1:])
    m.addConstr(regular.sum(axis=1)<=a['capacity'])
    def read(v):
        inv,q,e=np.rint(v.reshape(3,n,k)).astype('i4')
        return dict(inventory=inv,regular=q,emergency=e)
    return m,None,read


def verify(d,a,s):
    D=a['demand'];n=len(D);I=s['inventory'];Q=s['regular'];E=s['emergency']
    previous=np.vstack((a['initial'],I[np.arange(n-1)//2]))
    ok=(all(np.issubdtype(v.dtype,np.integer) and v.min()>=0 for v in (I,Q,E))
        and np.all(I<=a['stock_limit']) and np.all(E<=D+a['stock_limit']) and np.all(Q.sum(axis=1)<=a['capacity'])
        and np.array_equal(I+D,previous+Q+E))
    local=(I*a['holding']+Q*a['regular_price']+E*a['emergency_price']).sum(axis=1)
    # Accumulate conditional costs up the tree to check the objective without
    # reusing the forward node masses used in native objective construction.
    br=a['branch']
    for t in range(d['stages']-2,-1,-1):
        h=np.arange(2**t-1,2**(t+1)-1)
        local[h]+=br[h]*local[2*h+1]+(1-br[h])*local[2*h+2]
    return dict(passed=bool(ok),objective=float(local[0]))
