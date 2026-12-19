"""P0540 registered large-instance feasibility checks."""

import math

from fractions import Fraction as F

import numpy as np

class _Invalid(ValueError):
    pass

def _check(ok, message):
    if not ok:
        raise _Invalid(message)

def _ints(s, name, shape, low, high):
    _check(name in s, f'missing {name}')
    x = np.asarray(s[name])
    _check(x.shape == shape, f'{name} must have shape {shape}')
    _check(x.dtype.kind in 'biuf', f'{name} must be numeric')
    if x.dtype.kind == 'f':
        _check(np.isfinite(x).all() and np.equal(x, np.floor(x)).all(), f'{name} must be integral')
    _check(not x.size or (int(x.min()) >= low and int(x.max()) <= high), f'{name} must lie in [{low},{high}]')
    return x

def _scalar(s, name, low, high):
    shape = np.shape(s.get(name))
    _check(shape in ((), (1,)), f'{name} must be scalar')
    return int(_ints(s, name, shape, low, high).item())

def _result(value, kind):
    x = float(value)
    if kind == 'lower_bound' and F(x) > value:
        x = math.nextafter(x, -math.inf)
    if kind == 'upper_bound' and F(x) < value:
        x = math.nextafter(x, math.inf)
    return dict(passed=True, objective=x, objective_kind=kind)

def _observed_policy(d, arrays, s):
    """Check a stationary public-mode / latest-signal policy.

    The bound uses the given initial signal law, all hidden states, both
    public movements, and the action-specific transition and sensor laws.
    After two stages the remaining cost is bounded by a geometric tail.
    """
    _check(set(s)=={'signal_action'},'Expected signal_action indexed by public mode and last binary signal')
    n,h,L=d['public_modes'],d['hidden_states'],d['levels']
    policy=_ints(s,'signal_action',(n,2),0,1).astype('i1')
    a=dict(arrays)
    surv=F(d['survival']);u,v=surv.numerator,surv.denominator
    priors=list(map(F,d['initial_hidden_prior']))
    assert 0<u<v and n==L*L and len(priors)==h and sum(priors)==1 and all(q>=0 for q in priors)
    # Stage costs and closing costs have units of 1/1024. Keep the
    # non-survival factor exact by scaling each stage by v.
    co=a['cost_coefficients'].astype('i8')
    close=(v-u)*a['closing_cost'].astype('i8')
    worst=int((v*(co[:,:,0]+co[:,:,1]*a['backlog'].max()+co[:,:,2]*a['congestion'].max())+close).max())
    total=F(worst,v-u)*surv**2
    sen=a['signal_one_numerators'].astype('i8')
    den=a['signal_denominators'].astype('i8')
    for start in range(0,n,16384):
        ids=np.arange(start,min(start+16384,n))
        r,c=np.divmod(ids,L)
        def expense(rr,cc):
            scores=(co[:,:,0]+co[:,:,1]*a['backlog'][rr,None,None]+co[:,:,2]*a['congestion'][cc,None,None])
            return scores*v+close
        here=expense(r,c)
        for action in (0,1):
            future=np.zeros((len(ids),h),dtype='i8')
            H=a['transition_numerators'][action].astype('i8')
            for dr,dc in a['public_moves'][action]:
                rr=np.clip(r+dr,0,L-1);cc=np.clip(c+dc,0,L-1)
                choose=policy[rr*L+cc]
                costs=expense(rr,cc)
                for sign in (0,1):
                    prob=sen[action] if sign else den[action]-sen[action]
                    future+=prob*costs[np.arange(len(ids)),choose[:,sign]]
            for j in range(h):
                observed=(policy[:,0][ids]==action)*(den[0]-sen[0,j])+(policy[:,1][ids]==action)*sen[0,j]
                direct=int(observed@here[:,action,j])
                after=int(observed@(future@H[j]))
                expectation=F(direct,v)+surv*F(after,2*int(den[action])*int(H[j].sum())*v)
                total+=priors[j]*expectation/(n*int(den[0]))
    return _result(total/1024,'upper_bound')


def _p0540(d, a, s):
    if d.get('hidden_states',2)>2:
        return _observed_policy(d,a,s)
    import belief540 as kernel
    from belief540_verify import replay
    n = d['public_modes']
    g = _scalar(s, 'g', 4, 128)
    _check(g % 4 == 0, 'g must be a multiple of four')
    action = _ints(s, 'action', (n, g + 1), 0, 1).astype('u1', copy=False)
    a = dict(a)
    if g == 4 and 'values' not in s and ('scale' not in s):
        scale = 4096
        values = np.full((n, g + 1, 2), 18 * 1024 * scale, 'i4')
        channels = kernel.outcomes(a, g)
        for _ in range(24):
            after = np.empty_like(values)
            for i in range(0, n, 32768):
                sl = slice(i, min(i + 32768, n))
                geom = kernel.geometry(d, a, np.arange(sl.start, sl.stop))
                after[sl] = kernel.upper_backup(a, g, scale, values, action[sl], geom, channels)
            values = after
    else:
        scale = _scalar(s, 'scale', 1, 4096)
        values = _ints(s, 'values', (n, g + 1, 2), 0, 18 * 1024 * scale).astype('i4', copy=False)
    try:
        bound = replay(d, a, g, scale, values, action)
    except ValueError as exc:
        raise _Invalid(str(exc))
    return _result(bound, 'upper_bound')

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0540(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
