from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from replay import require
spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
generator = module_from_spec(spec)
spec.loader.exec_module(generator)

"""P0482 registered large-instance feasibility checks."""

import numpy as np

DT=1/16

E=65536

SD=128*E

def pattern():
    pulse=np.repeat([1,-1,-1,1],8).astype(np.int64);v=np.r_[0,np.cumsum(pulse)];p=np.r_[0,np.cumsum(v[:-1])]
    if v[-1] or p[-1]:raise ValueError('Reference segments fail to join')
    return pulse,p[:-1],v[:-1]

def forecasts(d, a):
    return generator.forecasts(d,a)

def tube(d, a):
    return generator.tube(d,a)

def _original(d,a,sol):
    u=np.asarray(sol['controls'],float);T=d['stages']
    if u.shape!=(T,) or not np.isfinite(u).all():return dict(passed=False,objective=0)
    pp,vv,sf=forecasts(d,a);v=np.r_[0,np.cumsum(u)*DT];p=np.r_[0,np.cumsum(v[:-1])*DT]
    e=p+1.5*v-(pp[:,0]+pp[:,1])/E;s=.75*sf/(32*E)-e-a['history256'][0]/256-np.cumsum(e)/32
    _,um,pm,vm=tube(d,a);road=p+np.arange(T+1)*d['base_speed']*DT
    diff=v[:-1]-vv[:-1,2]/2048;obj=.5*abs(s[:-1]).sum()+.125*abs(u).sum()+np.hypot(p[:-1]-pp[:-1,2]/32768+.5*diff,2*diff).sum()
    err=max(0.,abs(s[-1]),abs(u).max()-um,abs(v).max()-vm,-pm-road.min(),road.max()-T*d['base_speed']*DT-pm)
    return dict(passed=bool(err<2e-5),objective=float(obj),terminal_sliding_error=float(s[-1]),maximum_violation=float(err))

def verify(d,a,s,instance,scratch):
    report = _original(d,a,s)
    if not report.get("passed"):
        return dict(passed=False, category="rejected", objective=None, reason="Generated constraints failed")
    return dict(passed=True, category="verified", objective=float(report["objective"]), feasibility_passed=True,
                verification_scope="generated_instance")
