"""P0193 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n,shared=d['orders'],d['shared']
    k=shared+d['dedicated']
    src,dst,sv,sp,ev,ep=(s[key] for key in ('from_node','to_node','start_v','start_p','end_v','end_p'))
    err=s['integer_error']
    if (any(q.ndim!=1 or not np.issubdtype(q.dtype,np.integer) for q in (src,dst,sv,sp,ev,ep))
            or any(np.any((q<0)|(q>=n)) for q in (src,dst,sp,ep)) or any(np.any((q<0)|(q>=k)) for q in (sv,ev))
            or not np.isfinite(err).all() or max(err)>1e-5 or len(src)!=len(dst) or len(sv)!=len(sp) or len(ev)!=len(ep)):
        return dict(passed=False,objective=0.)
    nxt=dict(zip(src.tolist(),dst.tolist()))
    ends=dict(zip(ev.tolist(),ep.tolist()))
    if len(nxt)!=len(src) or len(ends)!=len(ev) or len(set(sv.tolist()))!=len(sv) or set(ends)!=set(sv.tolist()):
        return dict(passed=False,objective=0.,reason='arc or vehicle duplication')
    value=0.
    seen=set()
    for veh,first in zip(sv,sp):
        path=[]
        now=int(first)
        while now not in seen:
            path.append(now)
            seen.add(now)
            if now not in nxt:
                break
            now=nxt.pop(now)
        else:
            return dict(passed=False,objective=0.,reason='repeated parcel')
        if path[-1]!=ends[veh] or len(path)>a['capacity'][veh]:
            return dict(passed=False,objective=0.,reason='endpoint or capacity')
        pos=a['depot']
        t=max(a['early'][veh],float(np.max(a['ready'][path])))
        miles=0.
        for node in path:
            dist=float(np.linalg.norm(pos-a['home'][node]))
            t+=dist+d['handling']
            if t>a['due'][node]+1e-5:
                return dict(passed=False,objective=0.,reason='missed parcel deadline')
            miles+=dist
            pos=a['home'][node]
        final=float(np.linalg.norm(pos-a['terminal'][veh]))
        if t+final>a['end'][veh]+1e-5:
            return dict(passed=False,objective=0.,reason='missed vehicle endpoint')
        miles+=final
        if veh<shared:
            extra=np.linalg.norm(a['personal'][veh]-a['depot'])-np.linalg.norm(a['personal'][veh]-a['terminal'][veh])
            value+=d['detour_rate']*(miles+extra)+d['per_order']*len(path)
        else:
            value+=a['van_factor'][0]*miles+a['van_fixed'][veh-shared]
    return dict(passed=bool(len(seen)==n and not nxt),objective=float(value))
