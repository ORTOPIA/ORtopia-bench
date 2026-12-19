"""P0532 registered large-instance feasibility checks."""

import numpy as np

def levels(a):
    l, r = a['left'], a['right']
    nx, ny = l.sum(), r.sum()
    sums = (2*np.cumsum(l)-l)[:,None]*ny + (2*np.cumsum(r)-r)*nx
    unique, inv = np.unique(sums, return_inverse=True)
    return unique/(2.*nx*ny), inv.ravel()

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
