"""Coupled local green-technology subsidies, market-specific stochastic supplier responses."""
import hashlib
import json
from pathlib import Path

import numpy as np
from core import sha


PARENT = '70356d947d4a4a1409656b3b245cda4ffea38b8ad4fb5f420387bd72b3be2f00'
METHOD = 'green_subsidy_supplier_equilibrium_and_strong_convex_dual'
SCOPE = 'geographic_market_subsidies_with_overlapping_expected_adoption_targets'
Q = 1 << 20
COUNT = 1_000_003




def coefficients(arrays):
    return (arrays['intercept_ticks'].astype('f8')/Q, arrays['unit_cost'].astype('f8'),
            (arrays['shock_linear'].astype('f8')+2*arrays['shock_quadratic'].astype('f8'))/64,
            arrays['shock_quadratic'].astype('f8')/48, arrays['quota_ticks'].astype('f8')/Q)


def response(s, A, c, H, J):
    p = c+s
    t = c/p
    r = c+2*s-A+H*t**2-J*t**3
    dr = 2+(-2*H*t**2+3*J*t**3)/p
    ddr = (6*H*t**2-12*J*t**3)/p**2
    return r, r+s*dr, 2*dr+s*ddr


def price_at_duals(lam, start, coeff):
    A, c, H, J, _ = coeff
    marginal = lam+np.roll(lam, 1)
    for _ in range(2):
        _, g, h = response(start, A, c, H, J)
        start = np.maximum(0., start-(g-marginal)/h)
    return start


def feasible_sales(s, coeff):
    A, c, H, J, quota = coeff
    # At s>=(A-c)/2, H*(c/p)^2-J*(c/p)^3 is nonnegative.
    s = np.maximum(s, (A-c)/2)
    deficit = np.maximum(0., quota-s-np.roll(s, -1))
    return np.ceil(Q*(s+0.5*np.maximum(deficit, np.roll(deficit, 1)))).astype('<i8')


def candidate_step(lam, extrapolated, s, coeff, momentum, step=0.8):
    s = price_at_duals(extrapolated, s, coeff)
    residual = coeff[-1]-s-np.roll(s, -1)
    new_lam = np.maximum(0., extrapolated+step*residual)
    extrapolated = new_lam+momentum*(new_lam-lam)
    return new_lam, extrapolated, s

