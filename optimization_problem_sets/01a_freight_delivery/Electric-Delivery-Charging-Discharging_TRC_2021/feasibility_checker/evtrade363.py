"""P0363 registered large-instance feasibility checks."""

def verify(d,a,s):
    n,ns,K,T,delta,Q,B=(d[k] for k in ('customers','stations','fleet','periods','period_length','capacity','battery'));o=n+ns;p=o+1
    import numpy as np
    a=dict(a)
    for key in ('arcs','charge','discharge'):
        z=s[key]
        if z.ndim!=2 or z.shape[0]!=3 or not np.all(np.isfinite(z)) or not np.all(z==np.rint(z)):
            return dict(passed=False,objective=0.)
        limits=(K,p+1,p+1) if key=='arcs' else (K,ns+2,T)
        if any(np.any((row<0)|(row>=lim)) for row,lim in zip(z,limits)):
            return dict(passed=False,objective=0.)
        s[key]=z.astype('i8')
    if any(s[key].shape!=(K,p+1) or not np.all(np.isfinite(s[key])) for key in ('arrival','battery','cargo')):
        return dict(passed=False,objective=0.)
    remaining=set(range(n));edges=list(map(tuple,s['arcs'].T));total=0.;longest=0;gain=0;loss=0
    ch=set(map(tuple,s['charge'].T));di=set(map(tuple,s['discharge'].T));seen_events=set();tol=1e-4
    error=s['integer_error']
    if (ch & di or len(ch)!=s['charge'].shape[1] or len(di)!=s['discharge'].shape[1]
            or error.shape!=(1,) or not 0 <= float(error[0]) <= 1e-5):
        return dict(passed=False,objective=0.)
    # Time windows and domains apply to every node for every vehicle, even
    # where the route never stops. A station with zero incoming flow has
    # zero arrival battery by the station-visit linking constraint.
    for name, lower, upper in (('arrival', np.maximum(0., a['early']), a['late']),
                               ('battery', 0., B), ('cargo', 0., Q)):
        values=s[name]
        if np.any(values < lower-tol) or np.any(values > upper+tol):
            return dict(passed=False,objective=0.,reason=f'Invalid {name} domain or window')
    visited=np.zeros((K,ns),dtype=bool)
    for vehicle, _, destination in edges:
        if n<=destination<o:
            visited[vehicle,destination-n]=True
    if np.any(np.abs(s['battery'][:,n:o][~visited])>tol):
        return dict(passed=False,objective=0.,reason='Battery at an unvisited station')
    for k in range(K):
        seq=[(i,j) for l,i,j in edges if l==k];nxt=dict(seq);seen=set();i=o;bat=float(B);cargo=float(Q);prev=0.;stops=0
        while i not in seen:
            seen.add(i);time=float(s['arrival'][k,i]);early=float(a['early'][i]);late=float(a['late'][i])
            if not (early-tol<=time<=late+tol and prev<=time+tol and abs(float(s['battery'][k,i])-bat)<=tol and abs(float(s['cargo'][k,i])-cargo)<=tol):
                return dict(passed=False,objective=float(total))
            if i==o and abs(time)>tol:return dict(passed=False,objective=float(total))
            if i<n:
                if i not in remaining:return dict(passed=False,objective=float(total))
                remaining.remove(i);stops+=1
            ready=time+float(a['service'][i]);cargo-=a['quantity'][i]
            if i>=n:
                initial=bat;plus=minus=0
                for h in range(T):
                    z=(k,i-n,h)
                    if z not in ch and z not in di:continue
                    if i!=o and time>h*delta+tol:return dict(passed=False,objective=float(total))
                    seen_events.add(z);ready=max(ready,(h+1)*delta)
                    if z in ch:plus+=delta;bat+=delta;gain+=1;total+=a['buy'][h]
                    else:minus+=delta;bat-=delta;loss+=1;total-=a['sell'][h]
                    if not -tol<=bat<=B+tol:return dict(passed=False,objective=float(total))
                if plus>B-initial+tol or minus>initial+tol:return dict(passed=False,objective=float(total))
            if i==p:break
            if i not in nxt:return dict(passed=False,objective=float(total))
            j=nxt[i];prev=ready+float(a['travel'][i,j]);bat-=a['energy'][i,j];i=j
            if bat< -tol or cargo< -tol:return dict(passed=False,objective=float(total))
        if i!=p or len(seq)!=len(seen)-1 or len(nxt)!=len(seq):return dict(passed=False,objective=float(total))
        total+=d['overnight_rate']*(B-bat);longest=max(longest,stops)
    return dict(passed=bool(not remaining and seen_events==ch|di and len(edges)==len(set(edges))),objective=float(total),charge_periods=gain,discharge_periods=loss,longest_route=longest)
