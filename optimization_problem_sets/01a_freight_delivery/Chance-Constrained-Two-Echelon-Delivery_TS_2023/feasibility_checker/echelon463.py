"""P0463 registered large-instance feasibility checks."""

from itertools import combinations, permutations, product
from math import ceil
import numpy as np

def largest_route(d,a):
    n=d['customers'];w=d['atoms'];required=d['success_atoms'];cap=d['second_capacity']
    D=a['demand'];mean=int(D[0].sum()//w)
    assert np.all(D.sum(axis=1)==w*mean)
    # Among w equiprobable atoms, each good load is <= capacity and every bad
    # load is <= k*max_demand. Summing all atom loads gives a rigorous k bound.
    top=min(n,required*cap//(w*mean-(w-required)*int(D.max())))
    for k in range(top,0,-1):
        for group in combinations(range(n),k):
            if np.count_nonzero(D[list(group)].sum(axis=0)<=cap)>=required:return k
    raise ValueError('No serviceable customer')

def first_patterns(d,a):
    n,ns=d['customers'],d['satellites'];theta=d['first_capacity']//d['second_capacity'];cost=a['distance']
    depot=n+ns;patterns=[];prices=[]
    for p in product(range(theta+1),repeat=ns):
        if not 0<sum(p)<=theta:continue
        sites=[n+i for i,v in enumerate(p) if v]
        if len(sites)==1:best=int(cost[depot,sites[0]])
        else:
            best=min(sum(int(cost[i,j]) for i,j in zip((depot,)+seq,seq+(depot,))) for seq in permutations(sites))
        patterns.append(p);prices.append(best)
    return np.array(patterns,dtype=np.int32),np.array(prices,dtype=float)

def verify(d,arch,sol):
    n,ns=d['customers'],d['satellites'];D=arch['demand'];C=arch['distance'];pats,price=first_patterns(d,arch)
    arcs=[tuple(map(int,e)) for e in sol['arcs'].T];starts=[tuple(map(int,e)) for e in sol['starts'].T]
    ends=set(tuple(map(int,e)) for e in sol['ends'].T);singles=[tuple(map(int,e)) for e in sol['singletons'].T]
    tr=sol['trunks'];seen=set();used=set();routes=[];count=np.zeros(ns,dtype=int);cost=0
    valid=(float(sol['integrality_error'][0])<=1e-5 and len(tr)==len(pats) and np.all(tr>=0) and np.all(tr==np.rint(tr)))
    nxt={(s,i):j for s,i,j in arcs}
    for s,i in singles:
        if not 0<=s<ns or not 0<=i<n or i in seen:return dict(passed=False,objective=0.)
        seen.add(i);routes.append([i]);count[s]+=1;cost+=int(C[n+s,i])
    for s,first in starts:
        if not 0<=s<ns or not 0<=first<n:return dict(passed=False,objective=0.)
        seq=[];i=first
        while i not in seen and 0<=i<n:
            seq.append(i);seen.add(i)
            if (s,i) not in nxt:break
            j=nxt[s,i];used.add((s,i,j));i=j
        if len(seq)<2 or (s,seq[-1]) in nxt or (s,seq[-1]) not in ends:return dict(passed=False,objective=0.)
        ends.remove((s,seq[-1]));routes.append(seq);count[s]+=1
        cost+=int(C[n+s,first])+int(C[seq[-1],n+s])+sum(int(C[i,j]) for i,j in zip(seq,seq[1:]))
    good=[int(np.count_nonzero(D[r].sum(axis=0)<=d['second_capacity'])) for r in routes]
    valid=bool(valid and len(seen)==n and not ends and len(used)==len(arcs) and used==set(arcs) and
               np.array_equal(tr@pats,count) and good and min(good)>=d['success_atoms'] and
               tr.sum()>=ceil(n/(largest_route(d,arch)*(d['first_capacity']//d['second_capacity']))))
    return dict(passed=valid,objective=float(cost+tr@price),routes=len(routes),min_success_atoms=min(good,default=0),
                longest_route=max(map(len,routes),default=0),trunks=int(tr.sum()))
