"""P0492 registered large-instance feasibility checks."""

from itertools import product

def require(ok):
    if not ok:raise ValueError('IRP policy certificate is invalid')

def fleet(d):
    n=len(d['trip']);zero=(0,)*n;feasible={zero}
    # Each trip lasts at least four of ten units, so enumerating zero, one
    # and two ordered direct trips covers all physically possible single shifts.
    require(3*min(d['trip'])>d['work_time'])
    for k in (1,2):
        for seq in product(range(n),repeat=k):
            now=0;q=[0]*n
            for j in seq:
                q[j]+=1;now=max(now,d['window'][j][0])+d['trip'][j]
                if now>min(d['window'][j][1],d['work_time']):break
            else:feasible.add(tuple(q))
    require(d['vehicles']==2 and d['vehicle_capacity']==1 and d['capacity_per_customer']==2)
    return sorted({tuple(i+j for i,j in zip(x,y)) for x in feasible for y in feasible if all(i+j<=2 for i,j in zip(x,y))})
