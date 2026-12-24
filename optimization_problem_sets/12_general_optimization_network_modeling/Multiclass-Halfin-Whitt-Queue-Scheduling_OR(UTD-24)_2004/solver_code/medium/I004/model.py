import math


def _parameters(data):
    base = data.get("base_instance", data)
    raw = base.get("parameters", base)
    finite = raw.get("finite_system", base.get("finite_system", data.get("finite_system", {})))
    mu = tuple(map(float, raw["mu"]))
    gamma = tuple(map(float, raw["gamma"]))
    m = len(mu)
    servers = int(finite["N"] if "N" in finite else raw["N"])
    workloads = [float(arrival) / service for arrival, service in zip(raw["lambda"], mu)]
    total = math.fsum(workloads)
    z = tuple(workload / total for workload in workloads)
    alpha = float(raw["alpha"])
    theta = float(raw.get("theta", (1.0 - total / servers) * math.sqrt(servers)))
    c = tuple(float(raw["h"][i]) + gamma[i] * float(raw["p"][i]) for i in range(m))
    class_scales = [
        c[i] * (alpha + mu[i]) / (alpha + min(mu[i], gamma[i])) for i in range(m)
    ]
    fallback = min(range(m), key=lambda i: (class_scales[i], -i))
    return {
        "m": m,
        "mu": mu,
        "z": z,
        "alpha": alpha,
        "theta": theta,
        "x": tuple(map(float, raw["x"])),
        "policy_scale": class_scales[fallback],
    }


def _normal_probability(mean, sd):
    if sd == 0.0:
        return 1.0 if mean > 0.0 else (0.0 if mean < 0.0 else 0.5)
    return 0.5 * math.erfc(-mean / (math.sqrt(2.0) * sd))


def _normal_positive(mean, sd):
    if sd == 0.0:
        return max(mean, 0.0)
    ratio = mean / sd
    return max(
        0.0,
        sd * math.exp(-0.5 * ratio * ratio) / math.sqrt(2.0 * math.pi)
        + mean * _normal_probability(mean, sd),
    )


def _ou_partition(p, n):
    endpoints = []
    for k in range(n + 1):
        r = (n - k) / n
        factors = tuple(r ** (service / p["alpha"]) for service in p["mu"])
        sd = math.sqrt(max(0.0, math.fsum(
            share * (1.0 - factor * factor) for share, factor in zip(p["z"], factors)
        )))
        endpoints.append((r, factors, sd))
    return endpoints


def _ou_cells(p, x, partition):
    theta = p["theta"]
    shifted = tuple(value + theta for value in x)
    offset = -p["m"] * theta
    padding = 2.0e-13 * (1.0 + math.fsum(map(abs, shifted)) + abs(offset))
    r0, e0, s0 = partition[0]
    for k in range(1, len(partition)):
        r1, e1, s1 = partition[k]
        lower = offset
        upper = offset
        for value, f0, f1 in zip(shifted, e0, e1):
            a, b = value * f0, value * f1
            lower += min(a, b)
            upper += max(a, b)
        yield lower - padding, upper + padding, s0, s1, r0, r1, e0, e1
        r0, e0, s0 = r1, e1, s1


def _ou_value_bounds(p, x, partition):
    lower = 0.0
    upper = 0.0
    for ml, mh, s0, s1, r0, r1, _, _ in _ou_cells(p, x, partition):
        mass = (r0 - r1) / p["alpha"]
        lower += mass * _normal_positive(ml, s0)
        upper += mass * _normal_positive(mh, s1)
    padding = 2.0e-12 * (1.0 + upper)
    return max(0.0, lower - padding), upper + padding


def compute_upper_bound(data):
    p = _parameters(data)
    partition_size = 8192
    f_lower, f_upper = _ou_value_bounds(p, p["x"], _ou_partition(p, partition_size))
    k_upper = p["policy_scale"]
    return k_upper * f_upper
