"""Three continuous instances of Liu et al. (9). No discretization parameter."""

from fractions import Fraction

PROBLEM = "P0532"
RETIRED_OPTIONS = {}


def generate(seed, scale="large"):
    """The data are fixed within each tier. The common sampler passes a seed."""
    if scale == "small":
        marginals = [["uniform", 0, 1]] * 2
        cost = "x+y"
        h = dict(cut="1/2", polynomial_ascending=[[0, 2, -2], [1, -2, 2]])
    elif scale == "medium":
        marginals = [
            dict(quantile_ascending=[1, 1, 1]),
            dict(quantile_ascending=[0, 2, 0, 1]),
        ]
        cost = "x+y"
        h = dict(power=2)
    elif scale == "large":
        # Each triple [a,b,k] contributes (a+b*u)**k to a quantile product.
        marginals = [
            dict(quantile_factors=[[1, 1, 4], [2, 1, 3]]),
            dict(quantile_factors=[[1, 1, 4], [3, -1, -3]]),
        ]
        cost = "max(x,0)*max(y,0)"
        # h(t) = 1 - sum(w*(1-t)**m for [m,w] in powers) / sum(w).
        h = dict(complement_powers=[[2, 1], [5, 2], [9, 1]])
    else:
        raise ValueError(f"unknown scale {scale!r}")
    return (
        dict(
            problem=PROBLEM,
            model_id="distorted-optimal-transport-eq9",
            domain="all Borel couplings",
            marginals=marginals,
            cost=cost,
            distortion=h,
            objective="minimize the distorted expectation of c(X,Y) under the joint law",
        ),
        {},
    )


# Historical Example 2 diagnostics, applicable only to the small instance.
def h(t):
    return 2 * t * (1 - t) if t <= Fraction(1, 2) else 1 - 2 * t * (1 - t)


def quantile_primitive(t):
    # U[0,1] + U[0,1] under the comonotone coupling.
    return t * t


def transport(x, cut):
    if not 0 <= x <= 1 or not 0 <= cut <= 0.5:
        raise ValueError("map domain")
    return x if x <= cut else 1 + cut - x


def survival(z, cut):
    if z < 0:
        return 1
    if z < 2 * cut:
        return 1 - z / 2
    if z < 1 + cut:
        return 1 - cut
    return 0


def exact_test_cost(cut):
    # Rational input produces a Fraction, no rounding or quadrature.
    return 1 - cut + 2 * cut**2 - Fraction(2, 3) * cut**3


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
