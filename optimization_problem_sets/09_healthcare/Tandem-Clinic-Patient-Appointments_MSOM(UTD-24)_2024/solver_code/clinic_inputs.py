"""Expand P0001 medium input using the original draw order. No optimizer needed."""
import numpy as np


def draw(data):
    p = data['shared_clinic']
    n = p['patients']
    if (data['clinic_roster_layout'] != 'tandem-appointments-f64-v1'
            or type(n) is not int or n < 4 or p['scenarios'] != 5):
        raise ValueError('Invalid clinic roster')
    rng = np.random.Generator(np.random.PCG64(p['seed']))
    standard = rng.integers(8, 29, n, dtype=np.int16).astype(float) * .25
    wait = rng.integers(3, 14, n, dtype=np.int16).astype(float) * .25
    idle = rng.integers(3, 9, 2).astype(float) * .25
    overtime = rng.integers(7, 16, 2).astype(float) * .25
    last1 = rng.permutation([2., 3.5, 4., 6.25, 7.5])
    last2 = rng.permutation([1.5, 2.75, 3.25, 5.25, 6.])
    end1 = standard[:-1].sum() + last1
    hours = np.array([end1.mean(), (end1 + last2).mean()])
    return n, 5, standard, wait, idle, overtime, last1, last2, hours


def expand(data):
    """Return service times [scenario, patient, station], hours and unit costs."""
    n, scenarios, standard, w, i, o, last1, last2, h = draw(data)
    d = np.empty((scenarios, n, 2))
    d[:, :-1, 0] = standard[:-1]
    d[:, -1, 0] = last1
    d[:, :-1, 1] = d[:, 1:, 0]
    d[:, -1, 1] = last2
    return dict(duration=d, hours=h, wait=w, leisure=w, idle=i, recover=i, overtime=o)
