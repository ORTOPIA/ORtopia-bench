"""A scenario relaxation for urgent calls unreachable from any possible return leg."""

import numpy as np


def masses(d):
    p = d["parameters"]
    region = p["arrival"]
    c = np.array([q["rectangles"][0] for q in region["subregions"]])
    area = np.prod(c[:, 2:] - c[:, :2], axis=1)
    rho = np.array(region["intensity"]["densities"])
    rho /= np.array(region["intensity"]["aggregate_rates"])[:, None]
    assert np.allclose(rho @ area, 1.0)
    speed = p["travel"]["feature_time"]["speed"]
    size = np.pi * (speed * p["response_threshold"]) ** 2
    bounds = np.ones((len(rho), p["fleet_size"] + 1))
    for t, g in enumerate(rho):
        for k in range(1, bounds.shape[1]):
            limit = g * k * size + np.maximum(0.0, g[None, :] - g[:, None]) @ area
            bounds[t, k] = min(1.0, limit.min() + 1.0e-8)
    from disks526 import improve

    bounds[:, 1:] = improve(d, bounds)
    return bounds
