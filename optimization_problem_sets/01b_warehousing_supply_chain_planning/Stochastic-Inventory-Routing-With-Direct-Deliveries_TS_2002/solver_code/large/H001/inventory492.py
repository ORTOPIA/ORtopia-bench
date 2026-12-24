"""Exact individual-customer MDP, shared trips knapsack and fleet look-ahead from the source Algorithm 1."""
from fractions import Fraction as F
from itertools import product
import math
import numpy as np


def feasible_routes(d):
    n=len(d['trip']);T=d['work_time'];one={tuple([0]*n):[]}
    def visit(path,counts,t):
        for i,(length,window) in enumerate(zip(d['trip'],d['window'])):
            start=max(t,window[0]);end=start+length
            if counts[i]==2 or end>T or end>window[1]:continue
            action=list(counts);action[i]+=1;key=tuple(action)
            if key not in one:one[key]=path+[i]
            visit(path+[i],action,end)
    visit([],[0]*n,0)
    return one


def scenarios(d):
    return [(tuple(s['units']),s['weight']) for s in d['joint_demand']]


def gross(d,i,x,qty,p,local):
    tail=sum(pr*max(0,u-x-qty) for u,pr in p)
    return (d['sale'][i]-d['trip_cost'][i])*qty-d['holding'][i]*(x if local else x+qty)-d['penalty'][i]*tail


def customer(d,i,availability):
    weights=scenarios(d);total=sum(v for _,v in weights)
    p=[(u,F(sum(v for s,v in weights if s[i]==u),total)) for u in range(3)]
    gamma=F(d['discount']);q=[[F(int(z),int(sum(row))) for z in row] for row in availability]
    def transition(x,y):
        return [sum(pr for u,pr in p if max(0,x+y-u)==z) for z in range(3)]
    def equations(state,action,values):
        return gross(d,i,state,action,p,True)+gamma*sum(t*v for t,v in zip(transition(state,action),values))
    # Howard policy iteration on the expectation before observing the available trips.
    policy=[[0]*3 for _ in range(3)]
    for step in range(24):
        B=[[F(int(x==j)) for j in range(3)]+[F(0)] for x in range(3)]
        for x in range(3):
            for k in range(3):
                y=policy[x][k];pr=q[x][k]
                B[x][3]+=pr*gross(d,i,x,y,p,True)
                for j,t in enumerate(transition(x,y)):B[x][j]-=gamma*pr*t
        for j in range(3):
            row=next(k for k in range(j,3) if B[k][j]);B[row],B[j]=B[j],B[row]
            scale=B[j][j];B[j]=[x/scale for x in B[j]]
            for k in range(3):
                if k!=j:
                    scale=B[k][j];B[k]=[x-scale*y for x,y in zip(B[k],B[j])]
        vals=[r[-1] for r in B];matrix=[];next_policy=[]
        for x in range(3):
            arr=[];acts=[]
            for k in range(3):
                candidates=[equations(x,y,vals) for y in range(min(k,2-x)+1)]
                arr.append(max(candidates));acts.append(candidates.index(max(candidates)))
            matrix.append(arr);next_policy.append(acts)
        if next_policy==policy:
            assert all(vals[x]==sum(q[x][k]*matrix[x][k] for k in range(3)) for x in range(3))
            return matrix,p
        policy=next_policy
    raise ValueError('Individual policy iteration did not terminate')


def half(states,ts,H):
    v=np.zeros((1,H+1),dtype=object)
    for matrix,t in zip(states,ts):
        chunks=[]
        for x in range(3):
            y=v+matrix[x][0]
            for k in (1,2):
                amt=k*t
                if amt<=H:y[:,amt:]=np.maximum(y[:,amt:],v[:,:H+1-amt]+matrix[x][k])
            chunks.append(y)
        v=np.concatenate(chunks)
    return v


def fixed_point_simulation(d,lookup):
    n=len(d['trip']);pows=3**np.arange(n,dtype='i8');init=d['initial'];x=np.array(init,dtype='i4');counts=np.ones((n,3,3),dtype='i8')
    cumulative=np.cumsum([w for _,w in scenarios(d)]);cumtotal=int(cumulative[-1]);dem=np.array([v for v,_ in scenarios(d)],dtype='i4');seed=d['simulation_seed']
    for _ in range(d['simulation_days']):
        state=int(np.dot(x,pows))
        if lookup is None:
            order=sorted((int(x[i]),i) for i in range(n) if x[i]<2)
            dest=state+sum(int(pows[i]) for _,i in order[:d['vehicles']])
        else:dest=int(lookup[state])
        z=(dest//pows%3).astype('i4');cur=z-x
        for i in range(n):counts[i,x[i],cur[i]]+=1
        seed=(1664525*seed+1013904223)&0xffffffff
        s=int(np.searchsorted(cumulative,(seed*cumtotal)>>32,side='right'));x=np.maximum(0,z-dem[s])
    return counts


def integer_kernel(d,tables):
    n=len(tables);sums=3**n;ids=np.arange(sums,dtype='i4');pows=3**np.arange(n,dtype='i4');H=d['work_time']*d['vehicles']
    den=math.lcm(*(e.denominator for tab,_ in tables for v in tab for e in v))
    exact=[[[int(z*den) for z in line] for line in table] for table,_ in tables]
    mid=n//2;left=half(exact[:mid],d['trip'][:mid],H);right=half(exact[mid:],d['trip'][mid:],H)
    # Each high/low inventory split optimizes all allocations of the shared work
    # budget between the two customer sets. The halves are coupled by H.
    val=np.empty(sums,dtype=object);width=len(left)
    for b in range(0,len(right),40):
        r=right[b:b+40];ans=r[:,H,None]+left[:,0]
        for t in range(1,H+1):ans=np.maximum(ans,r[:,H-t,None]+left[:,t])
        val[b*width:(b+len(r))*width]=ans.ravel()
    joint=scenarios(d);W=sum(w for _,w in joint);gamma=F(d['discount'])
    # Immediate reward splits as a function of the final delivered stock and
    # a known linear term in starting inventory, because payment and travel
    # cost per delivered pallet are linear.
    R=[[(d['sale'][i]-d['trip_cost'][i])*s-d['holding'][i]*s-F(d['penalty'][i])*sum(pr*max(u-s,0) for u,pr in p)
         for s in range(3)] for i,(_,p) in enumerate(tables)]
    scale=math.lcm(den*W*gamma.denominator,*(x.denominator for line in R for x in line))
    final=np.zeros(sums,dtype=object)
    coords=[(ids//power%3).astype('i1') for power in pows]
    for i,line in enumerate(R):final+=np.array([int(z*scale) for z in line],dtype=object)[coords[i]]
    for law,weight in joint:
        idx=ids.copy()
        for i,amt in enumerate(law):
            if amt:idx-=pows[i]*np.minimum(coords[i],amt).astype('i4')
        mult=F(weight,W)*gamma*scale/den;assert mult.denominator==1;final+=val[idx]*mult.numerator
    return ids,pows,coords,final,scale


def action_map(d,ids,pows,coords,final,schedule):
    # An exact rank replaces comparisons of large rational numerators. Equal
    # values receive the same rank; lower destination IDs break remaining ties.
    indices=np.argsort(final,kind='stable');rank=np.empty(len(ids),'i4')
    rank[indices]=np.cumsum(np.r_[False,final[indices[1:]]!=final[indices[:-1]]],dtype='i4')
    lookup=ids.copy();moves=[]
    for trip in schedule:
        if not any(trip):continue
        feasible=np.ones(len(ids),bool)
        for i,y in enumerate(trip):
            if y:feasible&=coords[i]<=2-y
        eligible=ids[feasible];moves.append((eligible,int(np.dot(pows,trip))))
    for _ in range(d['vehicles']):
        old=lookup;lookup=old.copy()
        for where,shift in moves:
            a=old[where+shift];b=lookup[where];v=(rank[a]>rank[b])|((rank[a]==rank[b])&(a<b))
            lookup[where[v]]=a[v]
    return lookup


def solve(d):
    lookup=None;hist=[];one=feasible_routes(d);n=len(d['trip'])
    for it in range(d['iterations']):
        visits=fixed_point_simulation(d,lookup)
        tables=[customer(d,i,row) for i,row in enumerate(visits)]
        ids,pows,coords,gross_value,scale=integer_kernel(d,tables);lookup=action_map(d,ids,pows,coords,gross_value,one)
        initial=int(np.dot(pows,d['initial']));offset=sum(x*(a-c) for x,a,c in zip(d['initial'],d['sale'],d['trip_cost']))
        value=F(int(gross_value[int(lookup[initial])]),scale)-offset
        hist.append(dict(value=str(value),estimated_visits=visits.tolist(),policy=lookup.copy(),tables=[[[str(v) for v in row] for row in tab] for tab,_ in tables]))
    return hist
