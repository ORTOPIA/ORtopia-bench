"""Two-stage option under the transaction convention. Keep both timing readings."""

from scipy.special import gammaincc, gammainc


def sale(z, x):
    return z * gammaincc(x, z) + x * gammainc(x + 1, z)
