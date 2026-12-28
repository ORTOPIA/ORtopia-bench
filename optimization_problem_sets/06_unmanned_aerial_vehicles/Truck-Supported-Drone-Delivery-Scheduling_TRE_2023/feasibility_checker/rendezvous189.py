"""P0189 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    R,C,K,D=(d[k] for k in ('stops','customers','teams','drones'));n=R+2
    tk,src,dst,rd,dr,p,q,send,get,clk,late,active=(s[k] for k in ('truck','tail','head','team','drone','source','target','send','get','clocks','late','active'))
    if (not all(np.isfinite(u).all() for u in s.values()) or clk.shape!=(K,n+C) or late.shape!=(K,C) or active.shape!=(K,)
            or send.shape!=(4,C) or get.shape!=(4,C) or not len(src)==len(dst)==len(tk) or not len(rd)==len(dr)==len(p)==len(q)
            or any(not np.issubdtype(v.dtype,np.integer) for v in (tk,src,dst,rd,dr,p,q,send,get))):
        return dict(passed=False, objective=0., reason='Invalid array shape, numeric type or nonfinite value')
    if (any(np.any((v<0)|(v>=limit)) for v,limit in ((src,n-1),(dst-1,n-1),(p,n-1),(q-1,n-1),(tk,K),(rd,K),
               (dr,D),(send[0],K),(get[0],K),(send[1],D),(get[1],D),(send[2],n-1),(get[2],n-1)))
            or not np.array_equal(np.sort(send[3]),np.arange(C)) or not np.array_equal(np.sort(get[3]),np.arange(C))):
        return dict(passed=False, objective=0., reason='Index out of range or customer assignment not a permutation')
    peak=float(max(s['integer_error']))
    failure='integer decision residual'
    def le(label, z):
        nonlocal peak, failure
        current=float(np.max(z, initial=0.))
        if current>peak:
            peak=current
            failure=label
    for u in (clk,late,active):le('nonnegative time, delay or activity', -u)
    le('activation bound', active-1);le('integer activation', abs(active-np.rint(active)));le('route starting clock', abs(clk[:,0]))
    value=d['open_cost']*active.sum()+d['late_cost']*late.sum()
    sent=send[:,np.argsort(send[3])];got=get[:,np.argsort(get[3])]
    if not np.array_equal(sent[:2],got[:2]):return dict(passed=False, objective=0., reason='Pickup and recovery use different teams or drones')
    def chain(edges):
        succ=dict(edges)
        if len(succ)!=len(edges):return None
        cur=0;path=[0]
        while cur in succ:
            cur=succ.pop(cur);path.append(cur)
        return path if cur==n-1 and not succ else None
    for k in range(K):
        links=list(zip(src[tk==k].tolist(),dst[tk==k].tolist()))
        path=chain(links)
        if path is None:return dict(passed=False,objective=0.,reason='invalid ground route')
        use=sent[0]==k
        le('route activation', abs(active[k]-int(len(path)>2)));le('customer activation', float(np.any(use))-active[k])
        le('team capacity', a['demand'][use].sum()-d['capacity']);le('late delivery clock', clk[k,n:]-a['due']*use-late[k])
        road=set(links)
        for i,j in links:
            diff=a['road'][j]-a['road'][i]
            minutes=8*(np.linalg.norm(diff)+.28*abs(diff).sum())
            value+=minutes*d['truck_cost'];le('truck travel time', clk[k,i]+minutes-clk[k,j])
        stops=set(path)
        for h in range(D):
            riding=(rd==k)&(dr==h)
            rides=list(zip(p[riding].tolist(),q[riding].tolist()))
            if any(e not in road for e in rides):return dict(passed=False,objective=0.,reason='unsupported drone ride')
            drone_arcs=list(rides)
            for customer in np.flatnonzero(use&(sent[1]==h)):
                i=int(sent[2,customer]);j=int(got[2,customer])+1
                if i not in stops or j not in stops:return dict(passed=False,objective=0.,reason='unvisited rendezvous')
                drone_arcs.extend(((i,n+customer),(n+customer,j)))
                t1=4.1*np.linalg.norm(a['road'][i]-a['home'][customer])+.08
                t2=4.1*np.linalg.norm(a['road'][j]-a['home'][customer])+.08
                le('drone outbound time', clk[k,i]+t1-clk[k,n+customer]);le('drone return time', clk[k,n+customer]+t2-clk[k,j])
                value+=d['air_cost']*(t1+t2)
            if chain(drone_arcs) is None:return dict(passed=False,objective=0.,reason='invalid drone route')
    return dict(passed=bool(peak<=1e-5),objective=float(value),max_violation=peak,
                reason=None if peak<=1e-5 else f"{failure}: residual {peak:.12g}, tolerance 1e-5")
