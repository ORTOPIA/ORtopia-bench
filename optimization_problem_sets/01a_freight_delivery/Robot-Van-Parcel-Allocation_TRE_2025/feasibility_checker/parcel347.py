"""P0347 registered large-instance feasibility checks."""

import numpy as np

def valid_packages(d,a):
    return (a['grams']<=d['max_grams'])&(a['width']<=d['max_width'])

def verify(d,a,s):
    valid=valid_packages(d,a);xy=a['xy'];zone=a['zone'];N=len(xy);K=len(a['robot_limit'])
    vans=int(s['vans']);teams=[s['single'].reshape(-1,1),s['pair'].reshape(-1,2),s['triple'].reshape(-1,3)]
    chosen=np.concatenate([t.ravel() for t in teams])
    if len(chosen) and (chosen.min()<0 or chosen.max()>=N):return dict(passed=False,objective=0.)
    ok=bool(np.all(valid[chosen]) and len(np.unique(chosen))==len(chosen))
    robots=np.zeros(K,dtype=int)
    for team in teams:
        robots+=np.bincount(zone[team[:,0]],minlength=K)
        ok &= bool(np.all(zone[team]==zone[team[:,:1]]))
        for k in range(team.shape[1]):
            for j in range(k):
                ok &= bool(np.all(np.linalg.norm(xy[team[:,k]]-xy[team[:,j]],axis=1)<=d['distance']+1e-8))
    direct=N-len(chosen);work=direct+robots.sum()
    ok &= bool(np.all(robots<=a['robot_limit']) and vans>=1 and work<=d['van_capacity']*vans)
    obj=d['van_unit']*direct+d['robot_unit']*len(chosen)+(d['robot_fixed']+d['van_unit'])*robots.sum()+d['truck_fixed']*vans
    return dict(passed=bool(ok),objective=float(obj),parcels_by_robot=len(chosen),robots=int(robots.sum()))
