"""P0087 registered large-instance feasibility checks."""

from itertools import combinations
import numpy as np

def conflicts(a):
    staff, room = a['staff'], a['room']
    return [(i, j) for i, j in combinations(range(len(staff)), 2)
            if np.intersect1d(staff[i], staff[j]).size
            or np.intersect1d(room[i], room[j]).size]
