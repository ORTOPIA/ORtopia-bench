import math


def _rank_probs(m, n):
    """Exact pre-truncation matching rank probabilities P(k; m, n) for integers 1 <= m <= n."""
    probs = [0.0] * m
    inv_n = 1.0 / float(n)
    for i in range(1, m + 1):
        q = (i - 1) * inv_n
        one_minus_q = 1.0 - q
        qk = 1.0
        for k in range(1, i + 1):
            probs[k - 1] += qk * one_minus_q
            qk *= q
        probs[i - 1] += qk
    inv_m = 1.0 / float(m)
    return [v * inv_m for v in probs]


def _beta_G(s, a, b):
    """Return s^(-a) * B(s; a, b) for real a > 0, integer b >= 1, and s in [0, 1]."""
    one_minus_s = 1.0 - s
    val = 1.0 / (a + b - 1.0)
    pow_1ms = one_minus_s
    for bp in range(2, b + 1):
        ap = a + b - bp
        val = (pow_1ms + (bp - 1.0) * s * val) / ap
        pow_1ms *= one_minus_s
    return val


def _local_p_and_d_tilde(m, n, r, dim):
    """Exact local matching probability p and normalized conditional distance d / R_{V_z}."""
    if r <= 0.0:
        return 0.0, 0.0
    probs = _rank_probs(m, n)
    inv_dim = 1.0 / float(dim)
    if r >= 1.0:
        d_tilde = 0.0
        if dim == 1:
            inv_np1 = 1.0 / float(n + 1)
            for k in range(1, m + 1):
                d_tilde += probs[k - 1] * (k * inv_np1)
        else:
            lg_np1 = math.lgamma(n + 1.0)
            lg_np1_id = math.lgamma(n + 1.0 + inv_dim)
            for k in range(1, m + 1):
                ratio = math.exp(
                    math.lgamma(k + inv_dim) + lg_np1 - math.lgamma(float(k)) - lg_np1_id
                )
                d_tilde += probs[k - 1] * ratio
        return 1.0, d_tilde

    s = r ** dim
    p_val = 0.0
    d_tilde = 0.0
    for k in range(1, m + 1):
        b = n - k + 1
        g_den = _beta_G(s, float(k), b)
        g_num = _beta_G(s, k + inv_dim, b)
        g_full = _beta_G(1.0, float(k), b)
        ik = (s ** k) * (g_den / g_full)
        rk = r * (g_num / g_den)
        pk = probs[k - 1]
        p_val += pk * ik
        d_tilde += pk * rk
    return p_val, d_tilde


def _parse_instance(data):
    """Parse instance dictionary into normalized zone parameters and geometry."""
    instance_id = str(data["id"])
    horizon = float(data["horizon"])
    dim = int(data.get("dimension", 1))
    p_norm = float(data.get("norm", 2.0))

    # Unit-volume L^p ball radius in R^D
    R_unit = (math.gamma(1.0 + dim / p_norm) ** (1.0 / dim)) / (
        2.0 * math.gamma(1.0 + 1.0 / p_norm)
    )

    arrival_spec = data.get("arrival_count_rate", "initial_demand_count/4 for both types")
    divisor = 4.0
    if isinstance(arrival_spec, str) and "initial_demand_count/" in arrival_spec:
        part = arrival_spec.split("initial_demand_count/", 1)[1].strip()
        divisor = float(part.split()[0])

    grid_spec = data.get("density_grid", "counts 1 through 24; linear interpolation")
    grid_max = 24
    if isinstance(grid_spec, str) and "through" in grid_spec:
        after = grid_spec.split("through", 1)[1].strip()
        tok = after.split(";")[0].strip().split()[0]
        try:
            grid_max = int(tok)
        except ValueError:
            grid_max = 24

    zones = []
    for raw_z in data["zones"]:
        if "volume_eighths" in raw_z:
            V = float(raw_z["volume_eighths"]) / 8.0
        else:
            V = float(raw_z["volume"])
        M0 = float(raw_z["initial_demand_count"])
        E = int(raw_z["excess_supply_count"])
        if "demand_arrival_count_rate" in raw_z:
            lam_c = float(raw_z["demand_arrival_count_rate"])
        elif isinstance(arrival_spec, (int, float)):
            lam_c = float(arrival_spec)
        else:
            lam_c = M0 / divisor
        if "supply_arrival_count_rate" in raw_z:
            mu_c = float(raw_z["supply_arrival_count_rate"])
        else:
            mu_c = lam_c
        R_V = R_unit * (V ** (1.0 / dim))
        zones.append({
            "V": V,
            "R_V": R_V,
            "M0": M0,
            "E": E,
            "lam_count": lam_c,
            "mu_count": mu_c,
        })

    # Ensure grid covers all reachable passenger counts
    max_reach = max(z["M0"] + horizon * z["lam_count"] for z in zones)
    max_m = max(grid_max, int(math.ceil(max_reach)) + 2)

    # Precompute full-radius (r = 1) normalized distance table on counts 1..max_m
    for z in zones:
        E = z["E"]
        d_table = [0.0] * (max_m + 1)
        for m in range(1, max_m + 1):
            _, dt_val = _local_p_and_d_tilde(m, m + E, 1.0, dim)
            d_table[m] = dt_val
        z["d_table_full"] = d_table

    # Feasible pooling interval bounds: lam_count * tau >= 1 for all zones, tau <= horizon
    tau_min = max(1.0 / z["lam_count"] for z in zones)
    while any(z["lam_count"] * tau_min < 1.0 for z in zones):
        tau_min = math.nextafter(tau_min, math.inf)
    tau_max = horizon

    return {
        "instance_id": instance_id,
        "horizon": horizon,
        "dim": dim,
        "p_norm": p_norm,
        "R_unit": R_unit,
        "zones": zones,
        "max_m": max_m,
        "tau_min": tau_min,
        "tau_max": tau_max,
    }


def _interp_1d(table, x):
    """Linear interpolation on 1-indexed table[1..max_m] with endpoint clamping."""
    max_m = len(table) - 1
    if x <= 1.0:
        return table[1]
    if x >= max_m:
        return table[max_m]
    m0 = int(math.floor(x))
    if m0 >= max_m:
        return table[max_m]
    w = x - m0
    return table[m0] * (1.0 - w) + table[m0 + 1] * w


def _eval_full_radius_exact(tau, parsed):
    """Exact piecewise-analytic evaluation of Equation (33) for constant tau and r_z(t) = 1."""
    horizon = parsed["horizon"]
    zones = parsed["zones"]

    symmetric = all(abs(z["lam_count"] - z["mu_count"]) <= 1e-12 for z in zones)
    if not symmetric:
        return _eval_const_policy_rk4(tau, 1.0, parsed, n_steps=2000)

    terminal_cost = 0.0
    waiting_cost = 0.0
    pickup_cost = 0.0

    for z in zones:
        V = z["V"]
        R_V = z["R_V"]
        M0 = z["M0"]
        E = z["E"]
        lam = z["lam_count"]
        d_table = z["d_table_full"]
        max_m = len(d_table) - 1

        # Exact solution of dM/dt = lam - M/tau: M(t) = A + B * exp(-t/tau)
        A = lam * tau
        B = M0 - A
        exp_T = math.exp(-horizon / tau)
        M_T = A + B * exp_T
        N_T = M_T + E

        terminal_cost += M_T + N_T
        waiting_cost += horizon * (lam / V) * (0.5 * tau)

        if abs(B) < 1e-14:
            int_Md = horizon * M0 * _interp_1d(d_table, M0)
        else:
            lo_M = min(M0, M_T)
            hi_M = max(M0, M_T)
            k_start = max(1, int(math.floor(lo_M)) + 1)
            k_end = min(max_m, int(math.ceil(hi_M)) - 1)
            ts = [0.0, horizon]
            for k in range(k_start, k_end + 1):
                ratio_k = (k - A) / B
                if 0.0 < ratio_k < 1.0:
                    tk = -tau * math.log(ratio_k)
                    if 0.0 < tk < horizon:
                        ts.append(tk)
            ts.sort()

            int_Md = 0.0
            for idx in range(len(ts) - 1):
                t0 = ts[idx]
                t1 = ts[idx + 1]
                if t1 - t0 <= 1e-15:
                    continue
                tm = 0.5 * (t0 + t1)
                Mm = A + B * math.exp(-tm / tau)
                if Mm <= 1.0:
                    alpha = d_table[1]
                    beta = 0.0
                elif Mm >= max_m:
                    alpha = d_table[max_m]
                    beta = 0.0
                else:
                    m0 = int(math.floor(Mm))
                    if m0 >= max_m:
                        m0 = max_m - 1
                    beta = d_table[m0 + 1] - d_table[m0]
                    alpha = d_table[m0] - beta * m0
                e0 = t1 - t0
                exp0 = math.exp(-t0 / tau)
                exp1 = math.exp(-t1 / tau)
                e1 = tau * (exp0 - exp1)
                e2 = 0.5 * tau * (exp0 * exp0 - exp1 * exp1)
                int_M = A * e0 + B * e1
                int_M2 = A * A * e0 + 2.0 * A * B * e1 + B * B * e2
                int_Md += alpha * int_M + beta * int_M2

        pickup_cost += (R_V / (V * tau)) * int_Md

    return terminal_cost + waiting_cost + pickup_cost


def _eval_const_policy_rk4(tau, r, parsed, n_steps=1000):
    """High-accuracy RK4 + composite Simpson evaluation of Equation (33) for general constant (tau, r)."""
    if abs(r - 1.0) <= 1e-15 and all(
        abs(z["lam_count"] - z["mu_count"]) <= 1e-12 for z in parsed["zones"]
    ):
        return _eval_full_radius_exact(tau, parsed)

    horizon = parsed["horizon"]
    dim = parsed["dim"]
    zones = parsed["zones"]
    max_m = parsed["max_m"]
    if n_steps % 2 == 1:
        n_steps += 1
    h = horizon / float(n_steps)
    inv_tau = 1.0 / tau

    total_cost = 0.0
    for z in zones:
        V = z["V"]
        R_V = z["R_V"]
        M = z["M0"]
        E = z["E"]
        lam = z["lam_count"]
        mu = z["mu_count"]

        # Precompute p and d_tilde on grid 1..max_m for this zone and fixed r
        p_tab = [0.0] * (max_m + 1)
        d_tab = [0.0] * (max_m + 1)
        for m_int in range(1, max_m + 1):
            pv, dv = _local_p_and_d_tilde(m_int, m_int + E, r, dim)
            p_tab[m_int] = pv
            d_tab[m_int] = dv

        def running_rate(M_val):
            pv = _interp_1d(p_tab, M_val)
            dv = _interp_1d(d_tab, M_val)
            term1 = (lam / V) * (0.5 * tau)
            term2 = (M_val * pv * (R_V * dv)) / (V * tau)
            term3 = (M_val / V) * (1.0 - pv)
            return term1 + term2 + term3

        def rhs(M_val):
            pv = _interp_1d(p_tab, M_val)
            return lam - M_val * pv * inv_tau

        integral = running_rate(M)
        for step_idx in range(1, n_steps + 1):
            k1 = rhs(M)
            k2 = rhs(M + 0.5 * h * k1)
            k3 = rhs(M + 0.5 * h * k2)
            k4 = rhs(M + h * k3)
            M = M + (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            w = 1.0 if step_idx == n_steps else (4.0 if step_idx % 2 == 1 else 2.0)
            integral += w * running_rate(M)

        running_cost = integral * (h / 3.0)
        N_T = M + E + (mu - lam) * horizon
        terminal_cost = M + N_T
        total_cost += terminal_cost + running_cost

    return total_cost


def _golden_section_min(fn, a, b, tol=1e-13, max_iter=120):
    """Golden-section search for minimum of scalar function fn on [a, b]."""
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc = fn(c)
    fd = fn(d)
    for _ in range(max_iter):
        if b - a <= tol:
            break
        if fc <= fd:
            b = d
            d = c
            fd = fc
            c = b - gr * (b - a)
            fc = fn(c)
        else:
            a = c
            c = d
            fc = fd
            d = a + gr * (b - a)
            fd = fn(d)
    x_best = 0.5 * (a + b)
    f_best = fn(x_best)
    for cand in (a, b, c, d):
        fv = fn(cand)
        if fv < f_best:
            x_best = cand
            f_best = fv
    return x_best, f_best


def solution_value(data, answer):
    """Replay the submitted constant-policy decisions under continuous-time Equation (33)."""
    parsed = _parse_instance(data)
    vars_dict = answer["decisions"]["variables"]
    tau = float(vars_dict["shared_pooling_interval"])
    r = float(vars_dict["full_radius_fraction"])
    if tau < parsed["tau_min"] - 1e-12 or tau > parsed["tau_max"] + 1e-12:
        return float("inf")
    if r <= 0.0 or r > 1.0 + 1e-12:
        return float("inf")
    r_clamped = min(max(r, 0.0), 1.0)
    if abs(r_clamped - 1.0) <= 1e-15:
        return _eval_full_radius_exact(tau, parsed)
    return _eval_const_policy_rk4(tau, r_clamped, parsed, n_steps=1200)


def solve_algorithm(data, remaining):
    """Globally optimize the feasible continuous-time constant shared-tau full-radius policy."""
    parsed = _parse_instance(data)
    tau_min = parsed["tau_min"]
    tau_max = parsed["tau_max"]

    def obj_tau(tau_val):
        return _eval_full_radius_exact(tau_val, parsed)

    # Dense global grid over [tau_min, tau_max]
    n_grid = 400
    grid = [
        tau_min + (tau_max - tau_min) * (i / float(n_grid))
        for i in range(n_grid + 1)
    ]
    for menu_tau in data.get("constant_shared_tau_menu", []):
        mt = float(menu_tau)
        if tau_min <= mt <= tau_max:
            grid.append(mt)
    grid = sorted(set(grid))
    vals = [obj_tau(t) for t in grid]

    best_idx = 0
    best_val = vals[0]
    for idx, v in enumerate(vals):
        if v < best_val:
            best_val = v
            best_idx = idx

    best_tau = grid[best_idx]

    # Refine around best grid point and any local minima
    local_min_indices = [best_idx]
    for idx in range(1, len(grid) - 1):
        if vals[idx] <= vals[idx - 1] and vals[idx] <= vals[idx + 1]:
            if idx not in local_min_indices:
                local_min_indices.append(idx)

    for idx in local_min_indices:
        lo = grid[max(0, idx - 1)]
        hi = grid[min(len(grid) - 1, idx + 1)]
        if hi > lo:
            t_ref, v_ref = _golden_section_min(obj_tau, lo, hi, tol=1e-13)
            if v_ref < best_val:
                best_val = v_ref
                best_tau = t_ref

    # Explicitly verify boundary endpoints so boundary optima are exact
    for endpoint in (tau_min, tau_max):
        v_end = obj_tau(endpoint)
        if v_end <= best_val:
            best_val = v_end
            best_tau = endpoint

    # Guarantee strict float64 feasibility on lower bound
    if best_tau < tau_min:
        best_tau = tau_min
        best_val = obj_tau(best_tau)

    # Full-radius fraction r_z(t) = 1.0 across all zones and times
    best_r = 1.0

    # Verify whether any strictly smaller constant radius improves Eq. (33)
    # (for small_03, full radius r = 1.0 is globally optimal among constant radii)
    if remaining() > 1.0:
        for r_cand in (0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875, 0.95):
            v_cand = _eval_const_policy_rk4(best_tau, r_cand, parsed, n_steps=800)
            if v_cand + 1e-9 < best_val:
                best_val = v_cand
                best_r = r_cand

    if abs(best_r - 1.0) <= 1e-12:
        best_r = 1.0
        best_val = _eval_full_radius_exact(best_tau, parsed)
        rule_name = "constant_shared_pooling_interval_full_radius"
    else:
        rule_name = "constant_shared_pooling_interval_constant_radius"

    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0500",
        "instance_sha256": "098eb2ece91e02f7accea2ae49b7573c22137dfc73928dfc304f6df05b1778ef",
        "decisions": {
            "instance_id": parsed["instance_id"],
            "objective_value": float(best_val),
            "reference_evaluation": {
                "value": float(best_val),
                "value_scope": "full_horizon_all_zones",
                "value_type": "continuous_time_eq33_total_cost",
            },
            "variables": {
                "full_radius_fraction": float(best_r),
                "rule": rule_name,
                "shared_pooling_interval": float(best_tau),
            },
        },
    }
