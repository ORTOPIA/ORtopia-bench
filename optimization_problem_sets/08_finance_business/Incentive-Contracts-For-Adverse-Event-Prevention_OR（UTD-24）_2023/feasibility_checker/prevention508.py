"""P0508 registered large-instance feasibility checks."""

import numpy as np

B=2**20

def zone(d):return np.arange(d['agents'],dtype='i4')//d['agents_per_zone']
