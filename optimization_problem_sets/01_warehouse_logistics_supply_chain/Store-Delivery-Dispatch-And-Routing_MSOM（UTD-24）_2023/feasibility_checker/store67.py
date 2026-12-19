"""P0067 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,sol):
    n,H,K=d['customers'],d['periods'],d['fleet'];cost=0;seen=set();count=0;duration=[]
    starts=sol['starts'];ends=set(map(int,sol['ends']));edges=[tuple(map(int,z)) for z in sol['arcs'].T];nxt=dict(edges)
    if len(nxt)!=len(edges) or len(ends)!=len(sol['ends']):return dict(passed=False,objective=0.)
    used=set();lengths=[]
    for i in starts:
        i=int(i);prev=n;cum=0;elapsed=0;length=0
        while True:
            if not 0<=i<n or i in seen:return dict(passed=False,objective=0.)
            seen.add(i);elapsed+=int(a['travel'][prev,i])+(d['service'] if prev!=n else 0);cum+=int(a['demand'][i]);cost+=elapsed;length+=1
            if elapsed>d['latest_delivery'] or cum>d['capacity']:return dict(passed=False,objective=float(cost))
            if i not in nxt:break
            prev,i=i,nxt[i];used.add((prev,i))
        if i not in ends:return dict(passed=False,objective=float(cost))
        ends.remove(i);duration.append(elapsed+d['service']+int(a['travel'][i,n]));lengths.append(length)
    k=sol['dispatch']
    if k.shape!=(H,) or np.any(k!=np.rint(k)) or np.any(k<a['minimum']) or np.any(k>K):return dict(passed=False,objective=float(cost))
    k=k.astype(int);fleet=np.asarray(a['occupied'][1:],dtype=int).copy()
    for p in range(H):
        fleet[p]+=sum(val>a['clock'][p] for val in duration)+sum(int(a['retention'][m,p,k[m]]) for m in range(p+1))
        cost+=int(a['costs'][p,k[p]])
    good=(len(seen)==n and not ends and len(used)==len(edges) and len(starts)<=K-a['occupied'][0] and max(fleet)<=K and float(sol['integer_error'][0])<=1e-5)
    return dict(passed=bool(good),objective=float(cost),longest_route=max(lengths,default=0),current_routes=len(starts),peak_future_fleet=int(max(fleet)),
                last_current_busy_wave=int(sum(bool(any(v>c for v in duration)) for c in a['clock'])))
