"""P0072 registered large-instance feasibility checks."""

import numpy as np

def verify(d, a, solution):
    n, m, k, f = (d[key] for key in ("customers", "eligible", "trucks", "drones"))
    N, B = n + 1, d["big_m"]
    names = ("x", "y", "h", "u", "z", "omega", "arrival", "dwell")
    shapes = ((k, n*N), (k, f), (k, n), (n, m), (n, m), (k, n), (N,), (n,))
    candidate = [np.asarray(solution[key], dtype=float) for key in names]
    if any(v.shape != sh or not np.isfinite(v).all() for v, sh in zip(candidate, shapes)):
        return dict(passed=False, objective=0.)
    x, y, h, u, z, w, ar, phi = candidate
    error = 0.
    def le(lhs, rhs=0):
        nonlocal error
        error = max(error, float(np.max(np.asarray(lhs) - rhs, initial=0)))
    def eq(lhs, rhs=0):
        le(abs(np.asarray(lhs) - rhs))
    for v in candidate:
        le(-v)
    for v in candidate[:5]:
        le(v, 1)
        eq(v, np.rint(v))
    tail, head = np.nonzero(~np.eye(N, dtype=bool))
    tours = np.zeros((k, N, N))
    tours[:, tail, head] = x
    visit = tours.sum(axis=1)
    row = tours.sum(axis=2)
    truck = tours.sum(axis=0)
    launch, fleet = h.sum(axis=0), y.sum(axis=1)
    flown, chain = u.sum(axis=0), z.sum(axis=1)
    cargo = a["q"] + u @ a["q"][:m]
    eq(visit[:, 1:].sum(axis=0) + np.r_[flown, np.zeros(n-m)], 1)
    le(row[:, 0], 1)
    eq(visit, row)
    le(u, launch[:, None]); le(h, fleet[:, None]); le(h, visit[:, 1:])
    le(fleet, d["rack"]); le(u, a["energy_ok"]); eq(flown, z.sum(axis=0))
    le(z[:m] + launch[:m, None], 1 + u[:m]); le(z[m:], u[m:])
    le(z[:m], flown[:, None] + launch[:m, None])
    le(chain[None, :], fleet[:, None] + m * (1-h))
    le(chain, 1 + m * launch)
    le(cargo[None, :] - w, (a["q"] + a["energy_ok"] @ a["q"][:m]) * (1-visit[:, 1:]))
    le(w.sum(axis=1) + d["drone_weight"]*fleet, d["capacity"])
    le(a["road"][0, 1:] - ar[1:], B * (1-truck[0, 1:]))
    le(ar[1:, None]+phi[:, None]+a["road"][1:, :]-ar[None, :], B*(1-truck[1:, :]))
    le(ar[1:, None]+d["launch_time"]+a["air"][1:, 1:m+1]-ar[None, 1:m+1], B*(2-z-u))
    for i in range(m):
        le(u[:, i, None]-u, 1+launch[i]-z[i])
        trip = a["drone_service"][i] + a["air"][i+1, 1:, None] + d["launch_time"] + a["air"][1:, 1:m+1]
        le(ar[i+1]+trip-ar[1:m+1], B*(2-z[i]-u[:, i, None]))
    le(a["service"] * visit[:, 1:].sum(axis=0), phi)
    le(ar[1:m+1]+a["drone_service"][:m]+a["air"][1:m+1, 1:].T-ar[1:, None]-phi[:, None], B*(1-u))
    le(ar, a["deadlines"]); le(y.sum(axis=0), 1)
    value = float(np.sum(truck * a["road"]) + phi.sum())
    return dict(passed=bool(error <= 2e-5), objective=value, maximum_violation=error,
                truck_stops=int(np.rint(visit[:, 1:].sum())), drone_deliveries=int(np.rint(flown.sum())))
