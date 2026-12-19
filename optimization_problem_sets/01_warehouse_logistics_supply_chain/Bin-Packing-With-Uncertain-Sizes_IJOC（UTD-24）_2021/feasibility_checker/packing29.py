"""P0029 registered large-instance feasibility checks."""

import numpy as np

def loads(assign,sizes,m):
    return np.vstack([np.bincount(assign,weights=row,minlength=m) for row in sizes])

def verify(d,a,s):
    selected=s['assignment']; opened=s['opened']; z=s['satisfied'];n,m=a['quote'].shape
    if np.any((selected<0)|(selected>=m)):return dict(passed=False,objective=0.)
    volume=loads(selected,a['size'],m)
    physically_met=volume<=a['capacity']
    ok=(np.all(opened[selected]) and np.all(~z|physically_met) and np.all(a['probability']@z>=1-d['epsilon']-1e-7))
    value=a['opening']@opened+a['quote'][np.arange(n),selected].sum()
    return dict(passed=bool(ok),objective=float(value),minimum_bin_success_probability=float(np.min(a['probability']@physically_met)))
