"""Lower bound on excess travel caused by departures from service locations."""

import numpy as np
from overlap527 import mean_box


def moment(x, y):
    # Integral on [0,x] x [0,y], with continuous extension to a zero edge.
    return np.where(
        (x == 0.0) | (y == 0.0), 0.0, mean_box(np.maximum(x, 1.0e-50), np.maximum(y, 1.0e-50))
    )
