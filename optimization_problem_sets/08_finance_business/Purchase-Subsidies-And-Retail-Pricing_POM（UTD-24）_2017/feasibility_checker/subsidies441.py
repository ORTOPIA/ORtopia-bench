"""P0441 registered large-instance feasibility checks."""

import numpy as np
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
