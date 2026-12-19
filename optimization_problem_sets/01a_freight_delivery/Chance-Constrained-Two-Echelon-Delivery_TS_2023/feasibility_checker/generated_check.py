from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from replay import require
spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
generator = module_from_spec(spec)
spec.loader.exec_module(generator)

"""P0463 registered large-instance feasibility checks."""

from itertools import combinations, permutations, product
from math import ceil
import numpy as np

def largest_route(d, a):
    return generator.largest_route(d,a)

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

def _original(d,arch,sol):
    n,ns=d['customers'],d['satellites'];D=arch['demand'];C=arch['distance'];pats,price=first_patterns(d,arch)
    for field,num in [('arcs',3),('starts',2),('ends',2),('singletons',2)]:
        raw=sol[field]
        if raw.ndim!=2 or raw.shape[0]!=num or raw.dtype.kind not in 'iu' or raw.shape[1]>n:
            return dict(passed=False)
    if sol['trunks'].shape!=(len(pats),) or np.any(sol['trunks']>n):
        return dict(passed=False)
    if sol['integrality_error'].shape!=(1,) or sol['integrality_error'][0]<0:
        return dict(passed=False)
    arcs=[tuple(map(int,e)) for e in sol['arcs'].T];starts=[tuple(map(int,e)) for e in sol['starts'].T]
    ends=set(tuple(map(int,e)) for e in sol['ends'].T);singles=[tuple(map(int,e)) for e in sol['singletons'].T]
    if len(ends)!=sol['ends'].shape[1]:return dict(passed=False)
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
               np.array_equal(tr@pats,count) and good and min(good)>=d['success_atoms'])
    return dict(passed=valid,objective=float(cost+tr@price),routes=len(routes),min_success_atoms=min(good,default=0),
                longest_route=max(map(len,routes),default=0),trunks=int(tr.sum()))

def verify(d,a,s,instance,scratch):
    report = _original(d,a,s)
    if not report.get("passed"):
        return dict(passed=False, category="rejected", objective=None, reason="Generated constraints failed")
    return dict(passed=True, category="verified", objective=float(report["objective"]), feasibility_passed=True,
                verification_scope="generated_instance")
