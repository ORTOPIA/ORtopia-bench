"""P0094 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n=len(a['demand']);P=d['slots'];L=d['slot_length'];seen=set();total=0.;events=[]
    occupied=np.zeros(P,dtype='i2')
    def invalid():return dict(passed=False,objective=0.)
    for u in range(P):
        customer=int(s['first'][u]);length=int(s['duration'][u]);depart=float(s['departure'][u])
        if customer<0:
            if length or s['last'][u]>=0:return invalid()
            continue
        if not np.isfinite(depart) or depart < -2e-5 or length<1 or u+length>P:return invalid()
        clock=depart;load=0;prev=n
        while customer>=0:
            if customer>=n or customer in seen:return invalid()
            seen.add(customer);load+=a['demand'][customer]
            clock=max(clock+a['drive'][prev,customer],a['early'][customer])
            if clock>a['late'][customer]+2e-5:return invalid()
            clock+=a['service'][customer];total+=a['distance'][prev,customer]
            prev=customer;customer=int(s['next_customer'][customer])
        total+=a['distance'][prev,n];clock+=a['drive'][prev,n]
        if (prev!=s['last'][u] or clock>u*L+2e-5 or load>d['capacity']
                or d['unload_per_unit']*load>length*L):return invalid()
        occupied[u:u+length]+=1;events.extend(((depart,1),((u+length)*L,-1)))
    # Releases occur before departures at the identical boundary time.
    vehicles=0
    for _,change in sorted(events):
        vehicles+=change
        if vehicles>d['fleet']:return invalid()
    return dict(passed=bool(len(seen)==n and occupied.max()<=1),objective=float(total))
