from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from replay import require
spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
generator = module_from_spec(spec)
spec.loader.exec_module(generator)

"""P0010 registered large-instance feasibility checks."""

import numpy as np

def network(d, a):
    return generator.network(d,a)

def _original(d,data,sol):
    a=dict(data) if hasattr(data,'files') else data
    x=np.asarray(sol['v'],dtype=float)
    o,r,h=d['orders'],d['riders'],d['drones']
    alternatives=d["alternatives"]
    p=alternatives*o
    t=2*p
    u,v,fp,fl=network(d,a)
    k=len(u)
    widths=(t,t,t,h*len(fp),r*t,r*t,r,r*k)
    if x.shape!=(sum(widths),) or not np.isfinite(x).all():
        return dict(passed=False,objective=0.)
    beta,tc,td,dr,first,last,idle,links=np.split(x,np.cumsum(widths)[:-1])
    dr,first,last,links=(dr.reshape(h,len(fp)),first.reshape(r,t),last.reshape(r,t),links.reshape(r,k))
    violation=0.

    def le(z):
        nonlocal violation
        violation=max(violation,float(np.max(z,initial=0.)))

    le(-x)
    H=a['latest'].max()
    for z in (beta,dr,first,last,idle,links):
        le(z-1)
        le(abs(z-np.round(z)))
    served=beta[:p].reshape(o,alternatives).sum(axis=1)
    le(served-1)
    le(abs(served-beta[p:].reshape(o,alternatives).sum(axis=1)))
    le(tc-a['latest']*beta)
    le(td-H)
    le(tc[:p]+a['service'][:p]*beta[:p]-td[:p])
    le(td[p:]-tc[p:])
    le(dr.sum(axis=1)-1)
    flown=np.sum(dr*(a['reposition'][:,fp]+a['flight']),axis=1)
    le(flown-a['drone_limit'])
    used=dr.sum(axis=0)
    le(beta[fp]+beta[fl]-1-used)
    le(td[fp]+a['flight']-(H+a['flight'])*(1-used)-td[fl])
    le((a['drone_release'][:,None]+a['reposition'])*dr.reshape(h,p,alternatives).sum(axis=2)-td[:p])
    objective=a['order_value']@served-a['drone_cost']@flown
    total=np.zeros(t)
    for j in range(r):
        trip=links[j]
        out=np.bincount(u,weights=trip,minlength=t)+last[j]
        inc=np.bincount(v,weights=trip,minlength=t)+first[j]
        total+=out
        le(abs(inc-out))
        le(out-1)
        le(abs(first[j].sum()+idle[j]-1))
        le(abs(last[j].sum()+idle[j]-1))
        le((a['first'][j]+a['courier_release'][j])*first[j]-tc)
        step=a['service'][u]+a['empty'][u,v]
        le(tc[u]+step-(a['latest'][u]+step)*(1-trip)-tc[v])
        travel=(a['first'][j]@first[j]+(a['service']+a['last'][j])@last[j]+step@trip)
        le(travel-a['courier_limit'][j])
        objective-=a['courier_cost'][j]*travel
    le(abs(total-beta))
    return dict(passed=bool(violation<=1e-5),objective=float(objective),max_violation=violation)

def verify(d,a,s,instance,scratch):
    report = _original(d,a,s)
    if not report.get("passed"):
        return dict(passed=False, category="rejected", objective=None, reason="Generated constraints failed")
    return dict(passed=True, category="verified", objective=float(report["objective"]), feasibility_passed=True,
                verification_scope="generated_instance")
