"""Exact finite-type-order certificate for a short appointment list with many scenarios."""
import itertools
import math
import numpy as np


def earliest_schedule(d):
    I,J,N,T=d['I'],d['J'],d['N'],d['T'];beta=d['beta'];dur=np.asarray(d['z'])
    if I>5:return None
    # For each order, C is the vector of completion times before the next
    # appointment. Moving the next appointment later can only reduce its waiting
    # times, and increases subsequent completion times coordinatewise. Therefore
    # the earliest feasible integer appointment is optimal conditional on that order.
    pos=min(N-1,max(0,math.ceil((1-beta)*N)-1));best=None
    def tail(values):
        eta=float(np.partition(values,pos)[pos]);gamma=np.maximum(eta,values)
        return eta+float(np.sum(gamma-eta))/(N*beta),eta,gamma
    types=tuple(j for j,count in enumerate(d['I_j']) for _ in range(count));orders=sorted(set(itertools.permutations(types)));admissible=0
    for order in orders:
        y=[0];eta={};gam={};finish=dur[0,:,order[0]].copy()
        for i in range(1,I):
            allowed=d['tau'][order[i]]-d['varphi']/beta*i**((d['p']-1)/d['p']);lo=y[-1];hi=T+1
            while lo<hi:
                candidate=(lo+hi)//2;risk,_,_=tail(np.maximum(finish-candidate,0.))
                if risk<=allowed+1e-11:hi=candidate
                else:lo=candidate+1
            if lo>T:break
            y.append(lo);start=np.maximum(finish,lo);_,eta[str(i)],gam[str(i)]=tail(start)
            finish=start+dur[i,:,order[i]]
        if len(y)!=I:continue
        admissible+=1;objective,eta['0'],gam['0']=tail(np.maximum(finish,T));objective-=T
        if best is None or objective<best['objective']:
            best=dict(objective=objective,type_at_position=order,y=y,eta=eta,gamma=gam)
    if best is None:raise ValueError('No feasible integer appointment order')
    best['orders_checked']=len(orders);best['admissible_orders']=admissible
    return best
