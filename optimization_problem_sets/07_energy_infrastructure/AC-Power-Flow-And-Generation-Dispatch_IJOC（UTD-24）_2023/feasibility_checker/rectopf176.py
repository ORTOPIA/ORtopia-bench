"""P0176 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n=d['buses'];e=d['physical_branches'];g=d['generator_buses']
    for name,size in (('real',n),('imag',n),('pg',g),('qg',g),('pf',e),('qf',e),('pt',e),('qt',e)):
        if np.shape(s[name])!=(size,) or not np.isfinite(s[name]).all():
            return dict(passed=False,objective=0.)
    vol=s['real']+1j*s['imag'];u,v=a['origin'],a['destination']
    admittance=-a['G']-1j*a['B']
    current=admittance*(vol[u]-vol[v])
    sf=vol[u]*np.conj(current);st=-vol[v]*np.conj(current)
    injection=(a['shunt_g']-1j*a['shunt_h'])*abs(vol)**2+a['demand']+1j*a['reactive_demand']
    np.add.at(injection,u,sf);np.add.at(injection,v,st)
    gen=a['generator_bus']
    injection[gen]-=s['pg']+1j*s['qg']
    rotation=vol[u]*np.conj(vol[v])
    # A direct complex-phasor evaluation does not use the lifted variables.
    violation=max(float(np.max(np.abs(injection))),float(np.max(abs(s['pf']+1j*s['qf']-sf))),
                  float(np.max(abs(s['pt']+1j*s['qt']-st))),float(abs(s['imag'][0])),
                  *[float(np.max(x)) for x in (a['vmin']-abs(vol),abs(vol)-a['vmax'],
                    abs(sf)-a['rating_from'],abs(st)-a['rating_to'],-rotation.real,
                    a['angle_lo']*rotation.real-rotation.imag,rotation.imag-a['angle_hi']*rotation.real,
                    -s['pg'],s['pg']-a['pmax'],a['qmin']-s['qg'],s['qg']-a['qmax'])])
    objective=float(np.sum(a['quadratic']*s['pg']**2+a['marginal']*s['pg']+a['fixed']))
    return dict(passed=violation<=2e-5,objective=objective,max_physical_residual=violation,
                active_line_loss=float((sf.real+st.real).sum()))
