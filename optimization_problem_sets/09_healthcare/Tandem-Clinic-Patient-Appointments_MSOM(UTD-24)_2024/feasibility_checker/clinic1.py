"""H001 accepts a roster or the original roster plus full timing arrays."""
from clinic_replay import check_arrays


def verify(d, a, s):
    return check_arrays(a, s, tol=2e-5)
