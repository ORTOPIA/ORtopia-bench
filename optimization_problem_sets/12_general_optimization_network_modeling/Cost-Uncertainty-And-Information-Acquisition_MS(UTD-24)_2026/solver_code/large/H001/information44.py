"""K-adaptable information acquisition with a coupled polyhedral cost set (EC.12)."""
import numpy as np
from scipy import sparse
from core import csc_model




def matrices(a):
    n = len(a['upper'])
    m = n//2
    edges = a['edges']
    eye = sparse.eye(n, format='csr')
    pair = sparse.coo_matrix((np.ones(2*len(edges)), (np.repeat(np.arange(len(edges)), 2), edges.ravel())),
                             shape=(len(edges), n)).tocsr()
    A = sparse.vstack((eye, -eye, pair), format='csr')
    b = np.r_[a['upper'], np.zeros(n), a['pair_cap']]
    columns = np.tile(np.arange(n), 2)
    coeff = [sparse.coo_matrix((value.ravel(), (row.ravel(), columns)), shape=(n,n)).tocsr()
             for row, value in zip(a['cost_row'], a['cost_value'])]
    pools = a['capacity'].shape[1]
    budgets = []
    for t in range(3):
        rows, values = [], []
        for h in range(2):
            rows.append(np.repeat(a['membership'][t,h] + h*pools, 2))
            costly = (np.arange(n)%2 == np.repeat(a['high'][t], 2))
            if h:
                costly = ~costly
            values.append(1. + np.repeat(a['offset'][t,h], 2) + 2.*costly)
        budgets.append(sparse.coo_matrix((np.concatenate(values), (np.concatenate(rows), columns)),
                                         shape=(2*pools, n)).tocsr())
    pick = sparse.csr_matrix((np.ones(n), (np.arange(n)//2, np.arange(n))), shape=(m,n))
    return A, b, coeff, budgets, pick


def structure(d, a):
    n = len(a['upper'])
    e = a['edges']
    limits = a['upper'][e]
    return dict(coupled_uncertainty=bool(len(e) > n and np.all(a['pair_cap'] < limits.sum(axis=1)) and
                  np.all(a['pair_cap'] > limits.max(axis=1))),
                choices_affect_multiple_costs=bool(np.all(a['cost_row'][:,0] != a['cost_row'][:,1])),
                sensing_and_recourse=bool(d['K'] >= 2 and np.min(a['cost_value'][1]) > 0),
                conflicting_pool_demands=bool(np.all(a['capacity'] < 3.*3*d['pool_size'])
                    and np.all(a['capacity'] > 2.*3*d['pool_size'])),
                independent_two_stage_options=bool(n >= 4 and np.unique(a['cost_value'][2]).size == 2*n))


def build(env, d, a):
    n, K = len(a['upper']), d['K']
    A, b, C, B, pick = matrices(a)
    R = len(b)
    # Replacing each observed cost coordinate by the smallest of its shared
    # and policy-specific values preserves all downward-closed uncertainty
    # constraints. Its loss in any policy's cost is at most twice that
    # coordinate's maximum absolute cost times the sum of discrepancies.
    # L1 exact penalization therefore bounds the observation dual multipliers.
    maxcoef = np.asarray((abs(C[0]) + abs(C[1]) + abs(C[2])).sum(axis=1)).ravel().max()
    M = 2.*float(maxcoef) + 1.
    start = 0
    def alloc(width):
        nonlocal start
        start += width
        return start - width
    x, w, ys = alloc(n), alloc(n), [alloc(n) for k in range(K)]
    nbin = start
    alpha, beta = alloc(K), alloc(R)
    bk = [alloc(R) for k in range(K)]
    g = [alloc(n) for k in range(K)]
    barred = [[alloc(n) for _ in range(3)] for k in range(K)]
    rr, cc, vv, rhs, signs = [], [], [], [], []
    row0 = 0
    def add(count, sign, val, terms):
        nonlocal row0
        for location, block in terms:
            mat = block.tocoo()
            rr.append(mat.row + row0)
            cc.append(mat.col + location)
            vv.append(mat.data)
        rhs.append(np.broadcast_to(val, count))
        signs.append(np.full(count, sign))
        row0 += count

    I = sparse.eye(n, format='csr')
    ones = sparse.csr_matrix(np.ones((n, 1)))
    for group in (x, w, *ys):
        add(n//2, b'=', 1., [(group, pick)])
    add(1, b'=', 1., [(alpha, sparse.csr_matrix(np.ones((1, K))))])
    add(n, b'=', 0., [(beta, A.T)] + [(g[k], -I) for k in range(K)])
    for k in range(K):
        add(n, b'=', 0., [(bk[k], A.T), (g[k], I)] + [(barred[k][t], -C[t]) for t in range(3)])
        add(B[0].shape[0], b'<', a['capacity'].ravel(), list(zip((x,w,ys[k]), B)))
        for original, product_col in zip((x, w, ys[k]), barred[k]):
            add(n, b'<', 0., [(product_col, I), (original, -I)])
            add(n, b'<', 0., [(product_col, I), (alpha+k, -ones)])
            add(n, b'>', -1., [(product_col, I), (original, -I), (alpha+k, -ones)])
        # The unbarred gamma never occurs outside its four envelope bounds.
        # Set gamma=bar-gamma after solving to recover all original rows.
        add(n, b'<', 0., [(g[k], I), (w, -M*I)])
        add(n, b'>', 0., [(g[k], I), (w, M*I)])
    mat = sparse.coo_matrix((np.concatenate(vv), (np.concatenate(rr), np.concatenate(cc))), shape=(row0,start)).tocsc()
    del rr, cc, vv
    cost = np.zeros(start)
    for ptr in (beta, *bk):
        cost[ptr:ptr+R] = b
    lower = np.zeros(start)
    for ptr in g:
        lower[ptr:ptr+n] = -M
    upper = np.full(start, np.inf)
    upper[:nbin] = 1.
    types = np.full(start, b'C')
    types[:nbin] = b'B'
    model = csc_model(env, mat, cost, np.concatenate(signs), np.concatenate(rhs), types, ub=upper, lb=lower)
    model.Params.Method = 1
    model.Params.NodeMethod = 1
    def read(raw):
        def unpack(ptrs, width):
            return np.stack([raw[j:j+width] for j in ptrs])
        return dict(x=raw[x:x+n], w=raw[w:w+n], y=unpack(ys,n), alpha=raw[alpha:alpha+K],
                    beta=raw[beta:beta+R], beta_k=unpack(bk,R), gamma=unpack(g,n),
                    products=np.stack([unpack(terms,n) for terms in barred]))
    return model, None, read


def verify(d, a, s):
    A, b, C, B, pick = matrices(a)
    tol = 3e-5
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
