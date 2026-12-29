"""Physical FCFS replay shared by the four public clinic checkers."""
import numpy as np


def case_arrays(data):
    if 'sets' in data:
        from clinic_model import clinic_parameters
        _, _, _, d, w, l, i, r, o, h, _ = clinic_parameters(data)
    elif 'shared_clinic' in data:
        from clinic_inputs import expand
        return expand(data)
    elif 'costs_times_two' in data:
        d, h = np.array(data['D']), np.array(data['T'])
        w, l, i, r, o = (np.full(data['K' if k in 'WL' else 'N'], data['costs_times_two'][k]/2)
                          for k in 'WLIRO')
    else:
        return data  # H001 NPZ
    return dict(duration=d, hours=h, wait=w, leisure=l, idle=i, recover=r, overtime=o)


def array(raw, shape, label):
    a = np.asarray(raw)
    if a.dtype.kind not in 'fiu' or a.shape != shape or not np.isfinite(a).all():
        raise ValueError(f'Expected finite {label} with shape {shape}')
    return a.astype(float, copy=False)


def replay(data, appointments, tol=1e-6):
    a = case_arrays(data)
    d, h = a['duration'], a['hours']
    scenarios, patients, stations = d.shape
    A = array(appointments, (patients, stations), 'appointments')
    if (abs(A[0, 0]) > tol or A.min() < -tol or np.any(A > h + tol)
            or any(np.any(np.diff(A, axis=axis) < -tol) for axis in (0, 1))):
        raise ValueError('Appointment origin, bounds or ordering')
    s = np.empty(d.shape)
    r, v = np.empty_like(s), np.empty_like(s)
    for k in range(patients):
        for n in range(stations):
            t = A[k, n]
            r[:, k, n] = np.maximum(t, s[:, k, n-1] + d[:, k, n-1]) if n else t
            v[:, k, n] = np.maximum(t, s[:, k-1, n] + d[:, k-1, n]) if k else t
            s[:, k, n] = np.maximum(r[:, k, n], v[:, k, n])
    done = s+d
    f = np.maximum(h, done[:, -1, :])
    totals = dict(W=(s-r).sum(2), L=(r[:, :, 1:]-done[:, :, :-1]).sum(2),
                  I=(s-v).sum(1), R=(v[:, 1:, :]-done[:, :-1, :]).sum(1), O=f-h)
    costs = sum((totals[k]*a[name]).sum(1) for k, name in
                zip('WLIRO', ('wait', 'leisure', 'idle', 'recover', 'overtime')))
    return dict(a=A, r=r, v=v, s=s, f=f, q=costs, **totals)


def check_arrays(data, block, tol=1e-6):
    try:
        result = replay(data, block['appointments'], tol)
        for key in block.keys()-{'appointments'}:
            field = {'starts': 's', 'finish': 'f', 'ready': 'r', 'available': 'v'}[key]
            expected = result[field]
            if np.any(abs(array(block[key], expected.shape, key)-expected) > tol):
                raise ValueError(f'Inconsistent {key}')
        return dict(passed=True, category='verified', objective=float(result['q'].mean()))
    except (KeyError, TypeError, ArithmeticError, ValueError) as exc:
        return dict(passed=False, category='invalid_candidate', reason=str(exc)[:240])


def check_named(data, values, tol=1e-5):
    """After the legacy row audit, bind every time and cost to the same roster."""
    k, n, o = (data['sets'][key] for key in ('K', 'N', 'Omega'))
    result = replay(data, [[values[f'a_{i}_{j}'] for j in n] for i in k], tol)
    for w, sc in enumerate(o):
        for i, person in enumerate(k):
            for j, station in enumerate(n):
                for group in 'srv':
                    if abs(values[f'{group}_{sc}_{person}_{station}']-result[group][w,i,j]) > tol:
                        raise ValueError(f'Inconsistent {group} in {sc}')
        for j, station in enumerate(n):
            if abs(values[f'f_{sc}_{station}']-result['f'][w,j]) > tol:
                raise ValueError(f'Inconsistent finish in {sc}')
        if abs(values[f'q_{sc}']-result['q'][w]) > tol:
            raise ValueError(f'Inconsistent scenario cost in {sc}')
    return float(result['q'].mean())
