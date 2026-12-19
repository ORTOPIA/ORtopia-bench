"""P0071 registered large-instance feasibility checks."""

import numpy as np

def usage(a,times):
    airports=a['airports'];sectors=a['sectors']
    departures=np.zeros_like(a['depart_cap']);arrivals=np.zeros_like(a['arrive_cap'])
    occupancy=np.zeros_like(a['sector_cap'])
    np.add.at(departures,(airports[:,0],times[:,0]),1)
    np.add.at(arrivals,(airports[:,1],times[:,3]),1)
    for leg in (1,2):
        idx=sectors[:,leg-1]
        np.add.at(occupancy,(idx,times[:,leg]),1)
        np.add.at(occupancy,(idx,times[:,leg+1]),-1)
    return departures,arrivals,occupancy.cumsum(axis=1)

def verify(d,a,sol):
    t=sol['times'];base=a['base'];shift=t-base
    if np.any((shift<0)|(shift>d['width'])):return dict(passed=False,objective=0.)
    prev,nex=a['previous'],a['next'];dep,arr,sec=usage(a,t)
    ok=(np.all(np.diff(shift,axis=1)>=0) and np.all(t[prev,-1]+a['turn'][prev]<=t[nex,0])
        and np.all(dep<=a['depart_cap']) and np.all(arr<=a['arrive_cap']) and np.all(sec<=a['sector_cap']))
    ground=shift[:,0];air=shift[:,-1]-ground
    return dict(passed=bool(ok),objective=float(ground@a['ground']+air@a['air']),ground_delay_slots=int(ground.sum()),airborne_delay_slots=int(air.sum()))
