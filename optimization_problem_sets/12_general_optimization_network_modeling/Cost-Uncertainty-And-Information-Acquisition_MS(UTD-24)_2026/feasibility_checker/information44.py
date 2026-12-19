"""P0044 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def matrices(a):
    n = len(a['upper'])
    group = a.get("choice_group",np.arange(n)//2)
    m = int(group.max())+1
    tier = a.get("pool_tier",np.arange(n)%2)
    edges = a['edges']
    eye = sparse.eye(n, format='csr')
    pair = sparse.coo_matrix((np.ones(2*len(edges)), (np.repeat(np.arange(len(edges)), 2), edges.ravel())),
                             shape=(len(edges), n)).tocsr()
    A = sparse.vstack((eye, -eye, pair), format='csr')
    b = np.r_[a['upper'], np.zeros(n), a['pair_cap']]
    columns = np.tile(np.arange(n), a['cost_row'].shape[1])
    coeff = [sparse.coo_matrix((value.ravel(), (row.ravel(), columns)), shape=(n,n)).tocsr()
             for row, value in zip(a['cost_row'], a['cost_value'])]
    pools = a['capacity'].shape[1]
    budgets = []
    for t in range(3):
        rows, values = [], []
        for h in range(2):
            rows.append(a['membership'][t,h,group] + h*pools)
            costly = (tier == a['high'][t,group])
            if h:
                costly = ~costly
            values.append(1. + a['offset'][t,h,group] + 2.*costly)
        budgets.append(sparse.coo_matrix((np.concatenate(values), (np.concatenate(rows), np.tile(np.arange(n), 2))),
                                         shape=(2*pools, n)).tocsr())
    pick = sparse.csr_matrix((np.ones(n), (group, np.arange(n))), shape=(m,n))
    return A, b, coeff, budgets, pick

def verify(d, a, s):
    A, b, C, B, pick = matrices(a)
    tol = 3e-5
    n,K,m=len(a['upper']),d['K'],len(b)
    dims={'x':(n,),'w':(n,),'y':(K,n),'alpha':(K,),'beta':(m,),'beta_k':(K,m),'gamma':(K,n),'products':(K,3,n)}
    if any(s[k].shape!=v for k,v in dims.items()):return dict(passed=False)
    s={k:s[k].astype(float) for k in dims}
    x,w,y = s['x'], s['w'], s['y']
    ok = True
    for v in (x, w, *y):
        ok &= bool(np.max(np.abs(v-np.rint(v))) <= tol and np.all(v >= -tol) and np.all(v <= 1.+tol)
                   and np.all(np.abs(pick@v-1.) <= tol))
    alpha, beta, others, gamma = s['alpha'], s['beta'], s['beta_k'], s['gamma']
    ok &= bool(np.all(alpha >= -tol) and abs(alpha.sum()-1.) <= tol
               and np.all(beta >= -tol) and np.all(others >= -tol))
    ok &= bool(np.max(np.abs(A.T@beta - gamma.sum(axis=0))) <= tol)
    M = 2.*np.asarray((abs(C[0])+abs(C[1])+abs(C[2])).sum(axis=1)).max() + 1.
    for k, yy in enumerate(y):
        zg = s['products'][k]
        ok &= bool(np.all(np.abs(zg - alpha[k]*np.stack((x,w,yy))) <= tol)
                   and np.all(np.abs(gamma[k]) <= M*w+tol))
        ok &= bool(np.max(np.abs(A.T@others[k] + gamma[k] - C[0]@zg[0] - C[1]@zg[1] - C[2]@zg[2])) <= tol)
        ok &= bool(np.all(B[0]@x + B[1]@w + B[2]@yy <= a['capacity'].ravel()+tol))
    value = float(b @ (beta + others.sum(axis=0)))
    return dict(passed=bool(ok and np.isfinite(value)), objective=value)
