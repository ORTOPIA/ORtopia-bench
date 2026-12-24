from api import *

from fractions import Fraction as Q

from decimal import Decimal

import math, json, itertools,collections

from functools import lru_cache

def exact(sense,obj,decision,method,checks):
    obj=Q(obj); v=float(obj)
    decision['objective_value']=v
    checks['exact_value']=str(obj)
    save(sense,v,decision,bound=v,proof=True,method=method,checks=checks)

def p0540():
    dates=x['date_states'];budget=x['max_queries'];fee=Q(str(x['query_cost']))
    # Conditional costs are represented by unnormalized likelihoods times a common denominator.
    costs=[[Q(d['flight_costs'][j])for d in dates]for j in ('B6','DL')]
    D=math.lcm(fee.denominator,*[v.denominator for row in costs for v in row])
    costs=[[int(v*D)for v in r]for r in costs]
    pp=[d['query_weights']for d in dates];rows=[];nxt={};labels=['B6','DL','query']
    for t in range(budget,-1,-1):
        cur={};S=1000**(budget-t)
        for i in range(t+1):
            for j in range(t+1-i):
                k=t-i-j;weights=[a**i*b**j*c**k for a,b,c in pp];M=sum(weights)
                z=[sum(w*p for w,p in zip(weights,r))*S for r in costs]
                if t<budget:z.append(int(fee*D)*M*S+nxt[i+1,j]+nxt[i,j+1]+nxt[i,j])
                u=min(z);cur[i,j]=u;rows.append([i,j,k,labels[z.index(u)],u/(M*S*D)])
        nxt=cur
    assert len(rows)==math.comb(budget+3,3)
    exact('min',Q(cur[0,0],len(dates)*S*D),{'policy':rows[::-1]},'Integer likelihood dynamic programming over all posterior count states',dict(states=len(rows),root=rows[-1][3]))


if __name__=='__main__':
    p0540()
