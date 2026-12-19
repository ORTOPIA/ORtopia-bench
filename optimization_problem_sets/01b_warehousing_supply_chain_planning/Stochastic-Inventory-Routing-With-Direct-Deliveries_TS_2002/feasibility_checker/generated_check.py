"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


from fractions import Fraction
from functools import lru_cache


def exact_policy(d, routes, shipments):
    # Each fixed vehicle slot names a customer, or -1 when unused.
    # The quantity in that slot is a function of the initial local stock.
    # Zero deliveries skip the slot. A joint maximum-duration itinerary
    # certifies all possible daily routes by deletion of unused trips.
    n=len(d['trip'])
    C=d['capacity_per_customer']
    fleet=d['vehicles']
    Q=d['vehicle_capacity']
    slots=d['work_time']//min(d['trip'])
    require(routes.shape==(fleet,slots) and shipments.shape==(fleet,slots,C+1), 'Invalid fleet table')
    require(routes.dtype.kind in 'iu' and shipments.dtype.kind in 'iu' and
            np.all((routes>=-1)&(routes<n)) and np.all((shipments>=0)&(shipments<=Q)), 'Invalid customer or shipment')
    delivered=np.zeros((n,C+1),int)
    trips=np.zeros_like(delivered)
    for v in range(fleet):
        now=0
        for slot,i in enumerate(routes[v]):
            q=shipments[v,slot].astype(int)
            if i<0:
                require(not q.any(), 'Shipment in inactive slot')
                continue
            if not q.any():continue
            low,high=d['window'][i]
            now=max(now,low)+d['trip'][i]
            require(now<=min(d['work_time'],high), 'Vehicle time or customer window exceeded')
            trips[i]+=q>0
            delivered[i]+=q
    require(np.all(delivered+np.arange(C+1)<=C), 'Customer storage exceeded')
    # Equation (3) is additive. For a fixed itinerary each local transition
    # uses only the corresponding demand marginal, even with correlated
    # demands. Solve each discounted linear system over exact rationals.
    gamma=Fraction(d['discount'])
    law=d['joint_demand']
    total=sum(draw['weight'] for draw in law)
    score=Fraction()
    for i in range(n):
        A=[]
        for x in range(C+1):
            y=x+int(delivered[i,x])
            row=[Fraction(int(j==x)) for j in range(C+1)]
            value=Fraction((y-x)*d['sale'][i]-int(trips[i,x])*d['trip_cost'][i]-y*d['holding'][i])
            for draw in law:
                prob=Fraction(draw['weight'],total)
                u=draw['units'][i]
                value-=prob*d['penalty'][i]*max(0,u-y)
                row[max(0,y-u)]-=gamma*prob
            A.append(row+[value])
        for j in range(C+1):
            pivot=A[j][j]
            A[j]=[a/pivot for a in A[j]]
            for r in range(C+1):
                if r!=j:
                    a=A[r][j]
                    A[r]=[v-a*w for v,w in zip(A[r],A[j])]
        score+=A[d['initial'][i]][-1]
    return result(score,'exact_discounted_policy_value')


def full_policy(d,dest):
    # A full table encodes inventories in base C+1, customer zero first.
    n=len(d['trip'])
    C=d['capacity_per_customer']
    fleet=d['vehicles']
    Q=d['vehicle_capacity']
    m=(C+1)**n
    require(dest.shape==(m,) and dest.dtype.kind in 'iu' and np.all((dest>=0)&(dest<m)), 'Expected the full inventory-state table')
    def compatible(i,j):
        order=[i,j]
        now=0
        for c in order:
            lo,hi=d['window'][c]
            now=max(now,lo)+d['trip'][c]
            if now>min(hi,d['work_time']):return False
        return True
    pair=[[compatible(i,j) or compatible(j,i) for j in range(n)] for i in range(n)]
    @lru_cache(None)
    def cover(sequence,v):
        if not sequence:return True
        if len(sequence)>2*v:return False
        if len(sequence)<=v:return True
        if cover(sequence[1:],v-1):return True
        return any(pair[sequence[0]][sequence[j]] and cover(sequence[1:j]+sequence[j+1:],v-1) for j in range(1,len(sequence)))
    # Three direct trips cannot fit into one shift. Consolidating nonzero
    # shipments at a customer minimizes visit counts and never lengthens
    # the routes. Deleting a trip saves a nonnegative travel charge.
    require(3*min(d['trip'])>d['work_time'] and all(w[0]+t<=min(w[1],d['work_time']) for t,w in zip(d['trip'],d['window'])), 'Inconsistent shift data')
    p=np.array([(C+1)**i for i in range(n)],dtype=np.int64)
    law=d['joint_demand']
    W=sum(draw['weight'] for draw in law)
    gamma=Fraction(d['discount'])
    scale=1<<28
    reward=np.zeros(m,dtype=np.int64)
    children=np.empty((len(law),m),dtype=np.int32 if m<2**31 else np.int64)
    for start in range(0,m,32768):
        sl=slice(start,min(m,start+32768))
        z=dest[sl].astype(np.int64)
        source=np.arange(sl.start,sl.stop)
        x=(source[:,None]//p)%(C+1)
        y=(z[:,None]//p)%(C+1)
        require(np.all(y>=x),'Negative shipment')
        counts=(y-x+Q-1)//Q
        require(np.all(counts.sum(axis=1)<=2*fleet),'Too many visits')
        for visits in np.unique(counts,axis=0):
            require(cover(tuple(np.repeat(np.arange(n),visits)),fleet),'Incompatible direct trips')
        reward[sl]=W*((y-x)@d['sale']-counts@d['trip_cost']-y@d['holding'])
        for j,draw in enumerate(law):
            u=np.array(draw['units'])
            reward[sl]-=draw['weight']*(np.maximum(u-y,0)@d['penalty'])
            children[j,sl]=np.maximum(y-u,0)@p
    den=gamma.denominator*W
    require(int(np.abs(reward).max())*scale*gamma.denominator/(1-gamma)<2**61,'Fixed-point overflow')
    stage=reward*scale*gamma.denominator
    value=np.zeros(m,dtype=np.int64)
    for _ in range(160):
        rhs=stage.copy()
        for draw,future in zip(law,children):
            rhs+=gamma.numerator*draw['weight']*value[future]
        rhs//=den
        delta=rhs-value
        if int(delta.max())-int(delta.min())<=2:break
        if _<159:value=rhs
    index=int(p@d['initial'])
    return result((int(value[index])+Fraction(int(delta.min()))/(1-gamma))/scale,'discounted_policy_lower_bound')


def verify(d,a,s,instance,scratch):
    if set(s)=={'destination'}:
        return full_policy(d,s['destination'])
    require(set(s)=={'route_customers','shipment_by_stock'}, 'Submit a joint destination table or the stationary direct-delivery policy')
    return exact_policy(d,s['route_customers'],s['shipment_by_stock'])
