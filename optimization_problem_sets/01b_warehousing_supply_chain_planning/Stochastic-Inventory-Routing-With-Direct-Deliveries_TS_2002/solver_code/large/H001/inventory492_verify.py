"""Independent all-state verification of two customer approximations and physically feasible fleet improvements."""
from fractions import Fraction as Q
from itertools import product
import math
import numpy as np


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


def replay(d,prev):
    n=len(d['trip']);hist=[[[1 for _ in range(3)] for _ in range(3)] for _ in range(n)]
    digits=[3**i for i in range(n)];state=d['initial'][:];z=d['simulation_seed'];law=d['joint_demand'];W=sum(x['weight'] for x in law)
    for _ in range(d['simulation_days']):
        if prev is None:
            ordered=sorted(range(n),key=lambda j:(state[j],j));post=state[:]
            for j in [j for j in ordered if state[j]<2][:2]:post[j]+=1
        else:
            yy=int(prev[sum(x*w for x,w in zip(state,digits))]);post=[(yy//w)%3 for w in digits]
        for j,(x,y) in enumerate(zip(state,post)):hist[j][x][y-x]+=1
        z=(z*1664525+1013904223)%2**32;draw=z*W//2**32
        for row in law:
            if draw<row['weight']:break
            draw-=row['weight']
        state=[max(0,v-u) for v,u in zip(post,row['units'])]
    return hist


def local(d,visits,tables):
    n=len(tables);law=d['joint_demand'];W=sum(x['weight'] for x in law);g=Q(d['discount'])
    qq=[[[Q(v) for v in row] for row in tab] for tab in tables]
    for i in range(n):
        vals=qq[i];after=[sum(v*Q(ct,sum(cs)) for v,ct in zip(row,cs)) for row,cs in zip(vals,visits[i])]
        for x in range(3):
            for k in range(3):
                alternatives=[]
                for take in range(1+min(k,2-x)):
                    s=x+take
                    value=(d['sale'][i]-d['trip_cost'][i])*take-d['holding'][i]*x
                    for ev in law:
                        need=ev['units'][i];value+=Q(ev['weight'],W)*(g*after[max(0,s-need)]-d['penalty'][i]*max(need-s,0))
                    alternatives.append(value)
                require(vals[x][k]==max(alternatives))
    return qq


def allocation_table(tabs,trip,H):
    n=len(trip);ids=np.arange(3**n,dtype='i4');states=np.column_stack([(ids//(3**j))%3 for j in range(n)])
    result=np.full((len(ids),H+1),None,dtype=object)
    for k in product(range(3),repeat=n):
        t=sum(x*y for x,y in zip(trip,k))
        if t>H:continue
        v=np.zeros(len(ids),dtype=object)
        for j,used in enumerate(k):v+=np.array([tabs[j][i][used] for i in range(3)],dtype=object)[states[:,j]]
        if result[0,t] is None:result[:,t]=v
        else:result[:,t]=np.maximum(result[:,t],v)
    for t in range(1,H+1):
        if result[0,t] is None:result[:,t]=result[:,t-1]
        else:result[:,t]=np.maximum(result[:,t-1],result[:,t])
    return result


def system_values(d,tabs):
    n=len(tabs);N=3**n;id=np.arange(N,dtype='i4');bits=[3**j for j in range(n)];H=d['vehicles']*d['work_time']
    div=math.lcm(*(z.denominator for tab in tabs for row in tab for z in row));scaled=[[[int(z*div) for z in row] for row in tab] for tab in tabs]
    cut=(n+1)//2;lhs=allocation_table(scaled[:cut],d['trip'][:cut],H);rhs=allocation_table(scaled[cut:],d['trip'][cut:],H)
    V=np.empty(N,dtype=object);s0=len(lhs)
    for j in range(0,len(rhs),32):
        other=rhs[j:j+32];val=other[:,None,0]+lhs[None,:,H]
        for k in range(1,H+1):val=np.maximum(val,other[:,None,k]+lhs[None,:,H-k])
        V[j*s0:(j+len(other))*s0]=val.ravel()
    law=d['joint_demand'];g=Q(d['discount']);W=sum(ev['weight'] for ev in law);den=W*div*g.denominator
    sel=[id//b%3 for b in bits];net=np.zeros(N,dtype=object)
    for ev in law:
        nxt=np.zeros(N,'i4');pen=np.zeros(N,'i4')
        for i,u in enumerate(ev['units']):
            nxt+=bits[i]*np.maximum(sel[i]-u,0);pen+=d['penalty'][i]*np.maximum(u-sel[i],0)
        net+=ev['weight']*(g.numerator*V[nxt]-div*g.denominator*pen.astype(object))
    adj=np.zeros(N,dtype='i4')
    for i in range(n):adj+=(d['sale'][i]-d['trip_cost'][i]-d['holding'][i])*sel[i]
    net+=adj.astype(object)*den
    return net,den,sel


def check_all(d,history):
    n=len(d['trip']);N=3**n;pows=[3**k for k in range(n)];actions=fleet(d)
    admissible=np.zeros(N,bool)
    for move in actions:admissible[sum(a*b for a,b in zip(move,pows))]=True
    previous=None;report=[]
    for item in history:
        visit=replay(d,previous);require(visit==item['estimated_visits']);tabs=local(d,visit,item['tables'])
        H,den,sel=system_values(d,tabs);policy=np.asarray(item['policy']);require(policy.shape==(N,) and np.all(policy>=0) and np.all(policy<N))
        ids=np.arange(N,dtype='i4');delta=policy-ids
        require(np.all(delta>=0) and np.all(admissible[delta]))
        for x,b in zip(sel,pows):require(np.all(policy//b%3>=x))
        # Enumerate every feasible pair of vehicle itineraries. Exact score ranks
        # allow comparisons in every compatible source-state box without rounding.
        order=np.argsort(H,kind='stable');rank=np.empty(N,'i4');rank[order]=np.r_[0,np.cumsum(H[order[:-1]]!=H[order[1:]],dtype='i4')]
        a=rank.reshape((3,)*n);b=rank[policy].reshape((3,)*n);comparisons=0
        for move in actions:
            left=tuple(slice(0,3-k) for k in reversed(move));right=tuple(slice(k,3) for k in reversed(move))
            require(np.all(b[left]>=a[right]));comparisons+=b[left].size
        initial=sum(b*v for b,v in zip(pows,d['initial']));paid=Q(int(H[policy[initial]]),den)-sum((a-c)*x for a,c,x in zip(d['sale'],d['trip_cost'],d['initial']))
        require(paid==Q(item['value']));report.append(dict(exact_reference_state_value=str(paid),all_states=N,action_comparisons=comparisons,
            unique_fleet_delivery_vectors=len(actions),checked_local_availability_values=n*9,conditional_transition_counts_replayed=d['simulation_days']*n))
        previous=policy
    require(len(report)==d['iterations']);return report
