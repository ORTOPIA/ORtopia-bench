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
    return dict(_result(total/1024,'upper_bound'),
                verified_objective_interval=[None, str(total/1024)])


def _constant_action_value(a, action):
    """Solve the fixed-action Markov reward equations on each additive axis."""
    moves = a['public_moves'][action]
    transition = a['transition_numerators'][action]
    coeff = a['cost_coefficients'][action]
    if len(moves) != 2 or transition.shape != (2, 2):
        return None
    den = int(sum(transition[0]))
    if den <= 0 or int(sum(transition[1])) != den:
        return None
    P = [[F(int(x), 4*den) for x in row] for row in transition]
    # One half survival probability, with two equally likely public moves.
    result = F(0)
    for axis, grid in enumerate((a['backlog'], a['congestion'])):
        steps = sorted(int(m[axis]) for m in moves)
        if steps not in ([-1, 0], [0, 1], [0, 0]):
            return None
        ordered = grid[::-1] if steps[1] > 0 else grid
        prior = None
        subtotal = F(0)
        for x in ordered:
            static = prior is None or steps == [0, 0]
            copies = 2 if static else 1
            reward = []
            for h, row in enumerate(coeff):
                units = F(int(row[axis+1])*int(x))
                if axis == 0:
                    units += int(row[0]) + F(int(a['closing_cost'][h]), 2)
                if not static:
                    units += sum(p*v for p,v in zip(P[h], prior))
                reward.append(units)
            aa, bb = 1-copies*P[0][0], -copies*P[0][1]
            cc, dd = -copies*P[1][0], 1-copies*P[1][1]
            det = aa*dd - bb*cc
            prior = ((dd*reward[0]-bb*reward[1])/det,
                     (aa*reward[1]-cc*reward[0])/det)
            subtotal += sum(prior)
        result += subtotal / (2 * len(grid) * 1024)
    return result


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
    if np.all(action == action[0, 0]):
        exact = _constant_action_value(a, int(action[0, 0]))
        if exact is not None:
            _check(0 <= exact <= bound, 'Controller result exceeds its verified bound')
            return dict(passed=True, objective=float(exact), objective_exact=str(exact),
                        objective_kind='expected_policy_cost')
    return dict(_result(bound, 'upper_bound'),
                verified_objective_interval=[None, str(bound)])

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0540(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
