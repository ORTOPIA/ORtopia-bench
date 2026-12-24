"""Unrestricted finite coupling on irregular midpoint grids for distorted transport."""
import numpy as np
from scipy import sparse
from core import csc_model




def levels(a):
    l, r = a['left'], a['right']
    nx, ny = l.sum(), r.sum()
    sums = (2*np.cumsum(l)-l)[:,None]*ny + (2*np.cumsum(r)-r)*nx
    unique, inv = np.unique(sums, return_inverse=True)
    return unique/(2.*nx*ny), inv.ravel()


def structure(d, a):
    x, y = a['left'], a['right']
    z, _ = levels(a)
    return dict(unequal_bin_widths=bool(np.ptp(x)>0 and np.ptp(y)>0),
                positive_masses=bool(x.min()>0 and y.min()>0),
                fractional_assignments_required=bool(not np.any((x*y.sum())[:,None]==(y*x.sum())[None,:])),
                diverse_sum_thresholds=bool(len(z)>.96*len(x)*len(y)),
                both_distortion_branches=bool(z[0]<1<z[-1]))


def build(env, d, a):
    l, r = a['left'], a['right']; n, m = len(l), len(r)
    scale, factor = d['mass_scale'], d['objective_scale']
    z, inv = levels(a); e = n*m; k = len(z)-1
    # Tail t[j] is the total plan mass with cost strictly above z[j].
    # Tail recursions visit each cell once and leave the last known zero tail implicit.
    mask = inv<k
    costs = sparse.coo_matrix((np.ones(mask.sum()),(inv[mask],np.flatnonzero(mask))), shape=(k,e))
    I = sparse.eye(k, format='csr')
    diff = I-sparse.diags(np.ones(k-1), -1, shape=(k,k))
    row = sparse.kron(sparse.eye(n), np.ones((1,m)), format='csr')
    col = sparse.kron(np.ones((1,n)), sparse.eye(m), format='csr')[:-1]
    mat = sparse.bmat([[row,None,None],[col,None,None],[costs,diff,None],[None,I,-I]], format='csr')
    rhs = np.r_[scale*l/l.sum(), scale*r[:-1]/r.sum(), scale, np.zeros(k-1), np.full(k, scale/2)]
    sense = np.r_[np.full(n+m-1+k, b'='), np.full(k, b'<')]
    delta = np.diff(z)*factor
    cost = np.r_[np.zeros(e), 2*delta/scale, np.zeros(k)]
    square = np.r_[-2*delta/scale**2, 4*delta/scale**2]
    idx = np.arange(e,e+2*k,dtype='i4')
    # Minimization forces each excess to its smallest feasible value.
    ub = np.r_[np.minimum((scale*l/l.sum())[:,None], (scale*r/r.sum())[None,:]).ravel(), np.full(k, scale), np.full(k, scale/2)]
    model = csc_model(env, mat, cost, sense, rhs, np.full(e+2*k,b'C'), ub=ub, qobj=(square,(idx,idx)))
    model.ObjCon = factor*z[0]; model.Params.NonConvex = 2; model.Params.Method = 1
    model.Params.FeasibilityTol = 1e-8
    def reader(x):
        return dict(plan=x[:e].reshape(n,m), tail=x[e:e+k], excess=x[e+k:])
    return model, None, reader


def verify(d, a, s):
    scale, factor = d['mass_scale'], d['objective_scale']
    x, y = a['left'], a['right']
    mass = s['plan']/scale; z, inv = levels(a)
    by_cost = np.bincount(inv, weights=mass.ravel(), minlength=len(z))
    physical_tail = np.cumsum(by_cost[::-1])[::-1][1:]
    t, u = s['tail']/scale, s['excess']/scale
    err = float(max(np.max(np.abs(mass.sum(axis=1)-x/x.sum())),np.max(np.abs(mass.sum(axis=0)-y/y.sum()))))
    tail_error = float(np.max(np.abs(t-physical_tail)))
    raw = z[0]+np.diff(z)@(2*t-2*t*t+4*u*u)
    h = np.where(physical_tail<=.5, 2*physical_tail*(1-physical_tail),1-2*physical_tail*(1-physical_tail))
    business = z[0]+np.diff(z)@h
    ok = (mass.min()>=-2e-9 and err<=1e-7 and tail_error<=5e-7 and np.all(u>=np.maximum(0,t-.5)-1e-8)
          and np.all(u<=.5+1e-8) and raw+2e-6>=business)
    return dict(passed=bool(ok), objective=float(raw*factor), physical_distorted_expectation=float(business),
                maximum_marginal_error=err, maximum_tail_error=tail_error,
                continuous_optimum_discretization_error_at_most=float((x.max()/x.sum()+y.max()/y.sum())/2))
