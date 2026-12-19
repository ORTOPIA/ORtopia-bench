"""P0468 registered large-instance feasibility checks."""

def require(ok):
    if not ok:raise ValueError('Price certificate audit failed')
