"""Shared purchasing budgets and distribution capacity across heterogeneous markets."""
import numpy as np
import gurobipy as gp
from scipy import sparse


def regions(labels):
    return sparse.csr_matrix((np.ones(len(labels)), (labels, np.arange(len(labels)))),
                             shape=(int(labels.max())+1, len(labels)))


def response(a, rate):
    A, B, c = a['A'], a['B'], a['cost']
    k = c - rate
    p = (A + np.sqrt(A*A + 8*A*B*k))/(4*B)
    z = k/p
    q = (A-B*p)*(1-z)
    sales = q*(1+z)/2
    return p, q, sales, q*rate




def structure(d, a):
    _, q0, _, _ = response(a, 0)
    _, q1, _, bills = response(a, a['cost'])
    j = regions(a['depot'])
    return dict(individual_market_coefficients=bool(np.unique(a['B']).size==len(bills)),
                full_subsidy_exceeds_shared_funds=bool(bills.sum()>d['national_budget']),
                shared_distribution_binds_before_full_subsidy=bool(np.all((j@q0<a['storage']) & (a['storage']<j@q1))),
                each_pool_serves_multiple_markets=bool(np.min(np.bincount(a['depot']))>=2 and np.min(np.bincount(a['territory']))>=2))


def build(env, d, a):
    n = d['markets']
    A, B, c = a['A'], a['B'], a['cost']
    m = gp.Model(env=env)
    m.Params.NonConvex = 2
    r = m.addMVar(n, ub=c)
    p = m.addMVar(n, lb=c, ub=A/B)
    z = m.addMVar(n, ub=1)
    q = m.addMVar(n, ub=A)
    s = m.addMVar(n, ub=A)
    bill = m.addMVar(n, ub=A*c)
    # Bounded batches keep matrix quadratic-expression construction memory local.
    for start in range(0,n,2000):
        i=slice(start,min(start+2000,n))
        m.addConstr((2*B[i]*p[i])*p[i] == A[i]*(p[i]+c[i]-r[i]))
        m.addConstr(z[i]*p[i] == c[i]-r[i])
        m.addConstr(q[i] == (A[i]-B[i]*p[i])*(1-z[i]))
        m.addConstr(2*s[i] == q[i]*(1+z[i]))
        m.addConstr(bill[i] == r[i]*q[i])
    m.addConstr(bill.sum() <= d['national_budget'])
    m.addConstr(regions(a['territory'])@bill <= a['area_funds'])
    m.addConstr(regions(a['depot'])@q <= a['storage'])
    m.setObjective(s.sum(),gp.GRB.MAXIMIZE)
    return m, None, lambda x:dict(rate=x[:n],price=x[n:2*n],quantity=x[3*n:4*n],sales=x[4*n:5*n],bill=x[5*n:])


def verify(d,a,sol):
    r=sol['rate']
    p,q,s,b=response(a,r)
    tol=3e-5
    equal=all(np.allclose(sol[k],v,atol=tol,rtol=1e-5) for k,v in zip(('price','quantity','sales','bill'),(p,q,s,b)))
    fund=regions(a['territory'])@b
    use=regions(a['depot'])@q
    ok=(np.min(r)>=-tol and np.max(r-a['cost'])<=tol and b.sum()<=d['national_budget']*(1+1e-6)+tol
        and np.all(fund<=a['area_funds']*(1+1e-6)+tol) and np.all(use<=a['storage']*(1+1e-6)+tol))
    return dict(passed=bool(ok and equal),objective=float(s.sum()))
