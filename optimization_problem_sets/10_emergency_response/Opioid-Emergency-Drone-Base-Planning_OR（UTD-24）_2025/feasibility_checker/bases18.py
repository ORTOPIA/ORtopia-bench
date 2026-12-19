"""P0018 registered large-instance feasibility checks."""

import numpy as np

def verify(d, a, s):
    opts, assigned, opened, drones = a['allowed'], s['choice'], s['opened'], s['drones']
    tol = 2e-5
    eligible = opts == assigned[:, None]
    ok = bool(np.all(eligible.sum(axis=1) == 1) and np.all(np.isfinite(drones)) and
              np.all(np.abs(drones - np.rint(drones)) <= tol) and np.all(drones >= -tol)
              and np.all(drones <= 2.+tol) and np.all(np.abs(opened - (drones > .5)) <= tol)
              and abs(drones.sum() - d['fleet']) <= tol and opened.sum() <= d['max_bases'] + tol)
    if not ok:
        return dict(passed=False, objective=0.)
    ni = len(assigned)
    k = eligible.argmax(axis=1)
    E = a['service'][np.arange(ni), k]
    v = a['stilde'][np.arange(ni), k]
    rate = a['rate']
    obj = (a['distance'][np.arange(ni), k] / d['speed']) @ rate
    for j, fleet in enumerate(np.rint(drones).astype(int)):
        member = assigned == j
        if not member.any():
            ok &= bool(abs(s['native_u1'][j]) <= tol and abs(s['native_u2'][j]) <= tol)
            continue
        lm = rate[member]
        time = v[member]
        product = lm * time
        rho = product.sum()
        if fleet <= 0 or lm @ E[member] >= fleet or rho >= 1.:
            return dict(passed=False, objective=0.)
        num1 = product @ time
        prefix = np.cumsum(product*time) - product*time
        num2 = (product**2) @ time + 2.*product @ prefix
        u1, u2 = num1 / (1.-rho), num2 / (4.-rho**2)
        ok &= bool(np.isclose(s['native_u1'][j], u1, rtol=1e-5, atol=tol)
                   and np.isclose(s['native_u2'][j], u2, rtol=1e-5, atol=tol))
        obj += .5 * lm.sum() * ((u1 if fleet == 1 else 0.) + u2)
    return dict(passed=bool(ok), objective=float(obj / rate.sum()))
