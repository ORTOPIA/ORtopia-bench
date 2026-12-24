import math
import numpy as np
import gurobipy as gp

SCHEMA_VERSION = "benchmark.template.v1"
PROBLEM_ID = "P0056"
INSTANCE_SHA256 = "61e9cf2b37fa6e1edfe7080192bc68573354424e5e320b6b79bdc7a53e18a8d2"


def _parse_complex_matrix(mat):
    d = len(mat)
    out = np.zeros((d, d), dtype=np.complex128)
    for a in range(d):
        row = mat[a]
        for b in range(d):
            cell = row[b]
            out[a, b] = complex(float(cell["real"]), float(cell["imag"]))
    return out


def _prepare_instance(data):
    T = int(data["T"])
    dt = float(data["Delta_t"])
    alpha = float(data["alpha"])
    eta = float(data["eta"])
    theta = float(data["theta"])
    p = np.asarray(data["p"], dtype=np.float64)
    S = int(p.shape[0])

    H0 = _parse_complex_matrix(data["H^(0)"])
    d = int(H0.shape[0])
    channel_keys = sorted(data["H^(j)"].keys(), key=lambda x: int(x))
    J = len(channel_keys)

    Hj = np.zeros((J, d, d), dtype=np.complex128)
    for j, key in enumerate(channel_keys):
        Hj[j] = _parse_complex_matrix(data["H^(j)"][key])

    xi0 = np.asarray(data["xi_0"], dtype=np.float64)
    xi = np.zeros((J, S, T), dtype=np.float64)
    for j, key in enumerate(channel_keys):
        xi[j] = np.asarray(data["xi"][key], dtype=np.float64)

    X_init = _parse_complex_matrix(data["X_init"])
    X_targ = _parse_complex_matrix(data["X_targ"])
    X_targ_conj = np.conj(X_targ)

    eye_d = np.eye(d, dtype=np.complex128)
    # M[s, k] = A0[s, k] + sum_j u[j, k] * Bj[j, s, k]
    A0 = eye_d[None, None, :, :] - 1j * dt * (1.0 + xi0[:, :, None, None]) * H0[None, None, :, :]
    Bj = np.empty((J, S, T, d, d), dtype=np.complex128)
    for j in range(J):
        Bj[j] = -1j * dt * (1.0 + xi[j, :, :, None, None]) * Hj[j][None, None, :, :]

    return {
        "J": J,
        "T": T,
        "S": S,
        "d": d,
        "dt": dt,
        "alpha": alpha,
        "eta": eta,
        "theta": theta,
        "p": p,
        "channel_keys": channel_keys,
        "H0": H0,
        "Hj": Hj,
        "xi0": xi0,
        "xi": xi,
        "X_init": X_init,
        "X_targ": X_targ,
        "X_targ_conj": X_targ_conj,
        "A0": A0,
        "Bj": Bj,
    }


def _exact_cvar(F, p, eta):
    order = np.argsort(-F)
    S = F.shape[0]
    cum_p = 0.0
    k_star = S - 1
    for idx_pos in range(S):
        cum_p += float(p[order[idx_pos]])
        if cum_p >= eta - 1e-15:
            k_star = idx_pos
            break

    cand_positions = sorted(set([max(0, k_star - 1), k_star, min(S - 1, k_star + 1)]))
    best_zeta = float(F[order[k_star]])
    best_cvar = float("inf")
    best_r = None
    for pos in cand_positions:
        z = float(F[order[pos]])
        r = np.maximum(0.0, F - z)
        val = z + float(np.dot(p, r)) / eta
        if val < best_cvar:
            best_cvar = val
            best_zeta = z
            best_r = r
    return best_zeta, best_r, best_cvar


def _forward_simulate(inst, u):
    J = inst["J"]
    T = inst["T"]
    S = inst["S"]
    d = inst["d"]
    A0 = inst["A0"]
    Bj = inst["Bj"]
    X_init = inst["X_init"]
    X_targ_conj = inst["X_targ_conj"]

    M = A0.copy()
    for j in range(J):
        M += u[j][None, :, None, None] * Bj[j]

    X = np.empty((S, T + 1, d, d), dtype=np.complex128)
    X[:, 0] = X_init[None, :, :]
    for k in range(T):
        X[:, k + 1] = M[:, k] @ X[:, k]

    z = np.sum(X_targ_conj[None, :, :] * X[:, T], axis=(1, 2))
    m = np.abs(z)
    F = 1.0 - m / float(d)
    return M, X, z, m, F


def _evaluate_exact(inst, u):
    u_clamped = np.clip(np.asarray(u, dtype=np.float64), 0.0, 1.0)
    _, X, z, m, F = _forward_simulate(inst, u_clamped)
    zeta, r, cvar = _exact_cvar(F, inst["p"], inst["eta"])
    sos_diff = np.sum(u_clamped, axis=0) - 1.0
    sos_pen = float(np.dot(sos_diff, sos_diff))
    mean_loss = float(np.dot(inst["p"], F))
    obj = inst["alpha"] * mean_loss + (1.0 - inst["alpha"]) * cvar + inst["theta"] * sos_pen
    return {
        "u": u_clamped,
        "X": X,
        "z": z,
        "m": m,
        "F": F,
        "zeta": zeta,
        "r": r,
        "CVaR": cvar,
        "SOS1_penalty": sos_pen,
        "objective_value": obj,
    }


def _build_answer_from_eval(inst, ev):
    J = inst["J"]
    T = inst["T"]
    S = inst["S"]
    d = inst["d"]
    u = ev["u"]
    X = ev["X"]

    control_list = [[float(u[j, k]) for k in range(T)] for j in range(J)]
    states_list = []
    for s in range(S):
        scen_states = []
        for k in range(T + 1):
            mat = X[s, k]
            scen_states.append(
                {
                    "real": [[float(mat[a, b].real) for b in range(d)] for a in range(d)],
                    "imag": [[float(mat[a, b].imag) for b in range(d)] for a in range(d)],
                }
            )
        states_list.append(scen_states)

    return {
        "schema_version": SCHEMA_VERSION,
        "problem_id": PROBLEM_ID,
        "instance_sha256": INSTANCE_SHA256,
        "decisions": {
            "control": control_list,
            "states": states_list,
            "scenario_losses": [float(ev["F"][s]) for s in range(S)],
            "risk_threshold": float(ev["zeta"]),
            "risk_excess": [float(ev["r"][s]) for s in range(S)],
            "CVaR": float(ev["CVaR"]),
            "SOS1_penalty": float(ev["SOS1_penalty"]),
            "objective_value": float(ev["objective_value"]),
        },
    }


def _forward_and_jacobian(inst, u):
    J = inst["J"]
    T = inst["T"]
    S = inst["S"]
    d = inst["d"]
    Bj = inst["Bj"]
    X_targ = inst["X_targ"]

    M, X, z, m, F = _forward_simulate(inst, u)

    safe_m = np.where(m > 1e-15, m, 1.0)
    phase = np.where(m > 1e-15, z / safe_m, 0.0)
    Y = (-1.0 / float(d)) * phase[:, None, None] * X_targ[None, :, :]

    J_F = np.empty((S, J, T), dtype=np.float64)
    for k in range(T - 1, -1, -1):
        # Re(Tr(Y^H * Bj[j, s, k] * X[s, k])) = Re(sum_{a,b} conj((Y @ X_k^H)_{a,b}) * Bj[j, s, k, a, b])
        YXh_conj = np.conj(Y @ np.swapaxes(np.conj(X[:, k]), -1, -2))
        for j in range(J):
            J_F[:, j, k] = np.sum(YXh_conj * Bj[j, :, k], axis=(1, 2)).real
        Y = np.swapaxes(np.conj(M[:, k]), -1, -2) @ Y

    return F, J_F


def _smoothed_val_grad(inst, x, tau):
    J = inst["J"]
    T = inst["T"]
    alpha = inst["alpha"]
    eta = inst["eta"]
    theta = inst["theta"]
    p = inst["p"]

    JT = J * T
    u = x[:JT].reshape(J, T)
    zeta = float(x[JT])

    F, J_F = _forward_and_jacobian(inst, u)

    diff = F - zeta
    scaled = diff / tau
    # Stable softplus: tau * log(1 + exp(diff / tau))
    abs_s = np.abs(scaled)
    softplus = np.maximum(diff, 0.0) + tau * np.log1p(np.exp(-abs_s))
    # Stable sigmoid
    sig = np.where(
        scaled >= 0.0,
        1.0 / (1.0 + np.exp(-np.minimum(scaled, 500.0))),
        np.exp(np.maximum(scaled, -500.0)) / (1.0 + np.exp(np.maximum(scaled, -500.0))),
    )

    mean_loss = float(np.dot(p, F))
    smooth_cvar = zeta + float(np.dot(p, softplus)) / eta
    sos_diff = np.sum(u, axis=0) - 1.0
    sos_pen = float(np.dot(sos_diff, sos_diff))
    val = alpha * mean_loss + (1.0 - alpha) * smooth_cvar + theta * sos_pen

    w = p * (alpha + ((1.0 - alpha) / eta) * sig)
    grad_u = np.tensordot(w, J_F, axes=(0, 0)) + (2.0 * theta) * sos_diff[None, :]
    grad_zeta = (1.0 - alpha) * (1.0 - float(np.dot(p, sig)) / eta)

    g = np.empty(JT + 1, dtype=np.float64)
    g[:JT] = grad_u.ravel()
    g[JT] = grad_zeta
    return val, g


def _smoothed_val_only(inst, x, tau):
    J = inst["J"]
    T = inst["T"]
    alpha = inst["alpha"]
    eta = inst["eta"]
    theta = inst["theta"]
    p = inst["p"]

    JT = J * T
    u = x[:JT].reshape(J, T)
    zeta = float(x[JT])

    _, _, _, _, F = _forward_simulate(inst, u)
    diff = F - zeta
    abs_s = np.abs(diff / tau)
    softplus = np.maximum(diff, 0.0) + tau * np.log1p(np.exp(-abs_s))

    mean_loss = float(np.dot(p, F))
    smooth_cvar = zeta + float(np.dot(p, softplus)) / eta
    sos_diff = np.sum(u, axis=0) - 1.0
    sos_pen = float(np.dot(sos_diff, sos_diff))
    return alpha * mean_loss + (1.0 - alpha) * smooth_cvar + theta * sos_pen


def _projected_bfgs_continuation(inst, u0, taus, max_iters_per_tau, remaining=None, min_rem=0.0):
    J = inst["J"]
    T = inst["T"]
    JT = J * T
    n = JT + 1

    u_cur = np.clip(np.asarray(u0, dtype=np.float64), 0.0, 1.0)
    ev0 = _evaluate_exact(inst, u_cur)
    x = np.empty(n, dtype=np.float64)
    x[:JT] = u_cur.ravel()
    x[JT] = ev0["zeta"]

    lb = np.zeros(n, dtype=np.float64)
    ub = np.ones(n, dtype=np.float64)
    lb[JT] = -1e4
    ub[JT] = 1e4

    best_u = u_cur.copy()
    best_obj = ev0["objective_value"]

    for tau_idx, tau in enumerate(taus):
        if remaining is not None and remaining() <= min_rem:
            break
        # Refresh zeta to exact VaR at start of each smoothing stage
        ev_mid = _evaluate_exact(inst, x[:JT].reshape(J, T))
        if ev_mid["objective_value"] < best_obj:
            best_obj = ev_mid["objective_value"]
            best_u = ev_mid["u"].copy()
        x[JT] = ev_mid["zeta"]

        H = np.eye(n, dtype=np.float64)
        val, g = _smoothed_val_grad(inst, x, tau)
        max_it = max_iters_per_tau[tau_idx] if isinstance(max_iters_per_tau, (list, tuple)) else max_iters_per_tau
        tol = max(1e-10, 1e-3 * tau)

        for _ in range(max_it):
            if remaining is not None and remaining() <= min_rem:
                break
            binding = ((x <= lb + 1e-13) & (g > 0.0)) | ((x >= ub - 1e-13) & (g < 0.0))
            free = ~binding
            if not np.any(free):
                break
            g_free = g[free]
            if float(np.max(np.abs(g_free))) < tol:
                break

            d_dir = np.zeros(n, dtype=np.float64)
            H_ff = H[np.ix_(free, free)]
            d_free = -(H_ff @ g_free)
            dot_gd = float(np.dot(g_free, d_free))
            ng = float(np.linalg.norm(g_free))
            nd = float(np.linalg.norm(d_free))
            if dot_gd >= -1e-12 * ng * nd:
                H = np.eye(n, dtype=np.float64)
                d_free = -g_free
            d_dir[free] = d_free

            # Armijo backtracking along projected arc
            step = 1.0
            accepted = False
            for _ls in range(28):
                x_try = np.clip(x + step * d_dir, lb, ub)
                s_vec = x_try - x
                gs = float(np.dot(g, s_vec))
                if gs >= 0.0:
                    step *= 0.5
                    continue
                val_try = _smoothed_val_only(inst, x_try, tau)
                if val_try <= val + 1e-4 * gs:
                    accepted = True
                    break
                step *= 0.5

            if not accepted:
                # Fallback to steepest descent once if H was not identity
                if not np.allclose(H, np.eye(n)):
                    H = np.eye(n, dtype=np.float64)
                    d_dir = np.zeros(n, dtype=np.float64)
                    d_dir[free] = -g_free
                    step = 1.0
                    for _ls in range(28):
                        x_try = np.clip(x + step * d_dir, lb, ub)
                        s_vec = x_try - x
                        gs = float(np.dot(g, s_vec))
                        if gs >= 0.0:
                            step *= 0.5
                            continue
                        val_try = _smoothed_val_only(inst, x_try, tau)
                        if val_try <= val + 1e-4 * gs:
                            accepted = True
                            break
                        step *= 0.5
                if not accepted:
                    break

            val_new, g_new = _smoothed_val_grad(inst, x_try, tau)
            s_vec = x_try - x
            y_vec = g_new - g
            sy = float(np.dot(s_vec, y_vec))
            sn = float(np.linalg.norm(s_vec))
            yn = float(np.linalg.norm(y_vec))
            if sy > 1e-12 * sn * yn:
                rho = 1.0 / sy
                Hy = H @ y_vec
                yHy = float(np.dot(y_vec, Hy))
                H = H + (sy + yHy) * (rho * rho) * np.outer(s_vec, s_vec) - rho * (
                    np.outer(Hy, s_vec) + np.outer(s_vec, Hy)
                )
                H = 0.5 * (H + H.T)

            x = x_try
            val = val_new
            g = g_new
            if sn < 1e-13:
                break

    ev_end = _evaluate_exact(inst, x[:JT].reshape(J, T))
    if ev_end["objective_value"] < best_obj:
        best_obj = ev_end["objective_value"]
        best_u = ev_end["u"].copy()
    return best_u, best_obj


def _exact_nelder_mead_polish(inst, u0, rng, remaining=None, min_rem=0.0):
    J = inst["J"]
    T = inst["T"]
    n = J * T

    def eval_vec(vec):
        return _evaluate_exact(inst, np.clip(vec, 0.0, 1.0).reshape(J, T))["objective_value"]

    best_vec = np.clip(u0.ravel().copy(), 0.0, 1.0)
    best_val = eval_vec(best_vec)

    # Coordinate + random directional pattern polish first
    for step in (1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8):
        if remaining is not None and remaining() <= min_rem:
            break
        improved = True
        passes = 0
        while improved and passes < 6:
            improved = False
            passes += 1
            for idx in range(n):
                orig = best_vec[idx]
                for delta in (step, -step):
                    cand = min(1.0, max(0.0, orig + delta))
                    if cand == orig:
                        continue
                    best_vec[idx] = cand
                    v = eval_vec(best_vec)
                    if v < best_val - 1e-15:
                        best_val = v
                        orig = cand
                        improved = True
                    else:
                        best_vec[idx] = orig
            if remaining is not None and remaining() <= min_rem:
                break

    # Local Nelder-Mead simplex around best_vec to resolve any non-axis-aligned CVaR ridge
    for init_scale in (2e-3, 1e-5):
        if remaining is not None and remaining() <= min_rem:
            break
        simplex = np.empty((n + 1, n), dtype=np.float64)
        simplex[0] = best_vec
        for i in range(n):
            v = best_vec.copy()
            delta = init_scale if v[i] <= 0.5 else -init_scale
            v[i] = min(1.0, max(0.0, v[i] + delta))
            simplex[i + 1] = v
        fvals = np.array([eval_vec(simplex[i]) for i in range(n + 1)], dtype=np.float64)

        for _ in range(300):
            if remaining is not None and remaining() <= min_rem:
                break
            order = np.argsort(fvals)
            simplex = simplex[order]
            fvals = fvals[order]
            if fvals[-1] - fvals[0] < 1e-13:
                break

            centroid = np.mean(simplex[:-1], axis=0)
            xr = np.clip(centroid + 1.0 * (centroid - simplex[-1]), 0.0, 1.0)
            fr = eval_vec(xr)
            if fvals[0] <= fr < fvals[-2]:
                simplex[-1] = xr
                fvals[-1] = fr
                continue
            if fr < fvals[0]:
                xe = np.clip(centroid + 2.0 * (xr - centroid), 0.0, 1.0)
                fe = eval_vec(xe)
                if fe < fr:
                    simplex[-1] = xe
                    fvals[-1] = fe
                else:
                    simplex[-1] = xr
                    fvals[-1] = fr
                continue
            if fr < fvals[-1]:
                xc = np.clip(centroid + 0.5 * (xr - centroid), 0.0, 1.0)
                fc = eval_vec(xc)
                if fc <= fr:
                    simplex[-1] = xc
                    fvals[-1] = fc
                    continue
            else:
                xc = np.clip(centroid + 0.5 * (simplex[-1] - centroid), 0.0, 1.0)
                fc = eval_vec(xc)
                if fc < fvals[-1]:
                    simplex[-1] = xc
                    fvals[-1] = fc
                    continue
            # Shrink
            for i in range(1, n + 1):
                simplex[i] = np.clip(simplex[0] + 0.5 * (simplex[i] - simplex[0]), 0.0, 1.0)
                fvals[i] = eval_vec(simplex[i])

        best_idx = int(np.argmin(fvals))
        if fvals[best_idx] < best_val:
            best_val = float(fvals[best_idx])
            best_vec = simplex[best_idx].copy()

    return best_vec.reshape(J, T), best_val


def solve_algorithm(data, remaining):
    inst = _prepare_instance(data)
    J = inst["J"]
    T = inst["T"]
    seed = int(data.get("completion_seed", 42)) % (2**31 - 1)
    rng = np.random.default_rng(seed)

    total_rem = max(0.1, float(remaining()))
    polish_reserve = min(2.0, max(0.25, 0.20 * total_rem))

    # Immediate feasible baseline
    u_base = np.full((J, T), 1.0 / float(max(1, J)), dtype=np.float64)
    ev_best = _evaluate_exact(inst, u_base)
    best_u = ev_best["u"].copy()
    best_obj = ev_best["objective_value"]

    # Build diverse structured starting points
    starts = [
        np.full((J, T), 1.0 / float(max(1, J)), dtype=np.float64),
        np.zeros((J, T), dtype=np.float64),
        np.ones((J, T), dtype=np.float64),
        np.full((J, T), 0.5, dtype=np.float64),
    ]
    for j in range(J):
        u_one = np.zeros((J, T), dtype=np.float64)
        u_one[j, :] = 1.0
        starts.append(u_one)
    # Alternating channel patterns and ramps
    u_alt1 = np.zeros((J, T), dtype=np.float64)
    u_alt2 = np.zeros((J, T), dtype=np.float64)
    for k in range(T):
        u_alt1[k % J, k] = 1.0
        u_alt2[(k + 1) % J, k] = 1.0
    starts.extend([u_alt1, u_alt2])
    if J >= 2:
        ramp = np.linspace(0.0, 1.0, T)
        u_r1 = np.zeros((J, T), dtype=np.float64)
        u_r1[0] = ramp
        u_r1[1] = 1.0 - ramp
        u_r2 = np.zeros((J, T), dtype=np.float64)
        u_r2[0] = 1.0 - ramp
        u_r2[1] = ramp
        starts.extend([u_r1, u_r2])

    # Keep top distinct basins
    top_basins = [(best_obj, best_u.copy())]

    def record_candidate(u_cand, obj_cand):
        nonlocal best_u, best_obj
        if obj_cand < best_obj:
            best_obj = obj_cand
            best_u = u_cand.copy()
        # Check if distinct from existing basins
        for idx, (b_obj, b_u) in enumerate(top_basins):
            if float(np.linalg.norm(u_cand - b_u)) < 0.05:
                if obj_cand < b_obj:
                    top_basins[idx] = (obj_cand, u_cand.copy())
                return
        top_basins.append((obj_cand, u_cand.copy()))
        top_basins.sort(key=lambda item: item[0])
        if len(top_basins) > 8:
            top_basins.pop()

    explore_taus = [3e-2, 3e-3, 3e-4, 3e-5, 3e-6]
    explore_iters = [50, 50, 50, 60, 60]

    # Phase 1: Structured starts
    for u0 in starts:
        if remaining() <= polish_reserve:
            break
        u_sol, obj_sol = _projected_bfgs_continuation(
            inst, u0, explore_taus, explore_iters, remaining=remaining, min_rem=polish_reserve
        )
        record_candidate(u_sol, obj_sol)

    # Phase 2: Randomized multi-start (mix of uniform [0,1], simplex-biased, and corner-biased)
    max_random_starts = 350
    for trial in range(max_random_starts):
        if remaining() <= polish_reserve:
            break
        mode = trial % 4
        if mode == 0:
            u0 = rng.uniform(0.0, 1.0, size=(J, T))
        elif mode == 1:
            # Simplex-like starts (near SOS1 sum = 1)
            raw = rng.exponential(1.0, size=(J, T))
            u0 = np.clip(raw / np.maximum(np.sum(raw, axis=0, keepdims=True), 1e-12), 0.0, 1.0)
        elif mode == 2:
            # Bang-bang biased starts
            u0 = np.clip(rng.choice([0.05, 0.95], size=(J, T)) + rng.normal(0.0, 0.05, size=(J, T)), 0.0, 1.0)
        else:
            # Basin-hopping perturbation around one of the top basins
            base_u = top_basins[trial % len(top_basins)][1]
            scale = 0.25 if (trial % 8 < 4) else 0.10
            u0 = np.clip(base_u + rng.normal(0.0, scale, size=(J, T)), 0.0, 1.0)

        u_sol, obj_sol = _projected_bfgs_continuation(
            inst, u0, explore_taus, explore_iters, remaining=remaining, min_rem=polish_reserve
        )
        record_candidate(u_sol, obj_sol)

    # Phase 3: High-precision continuation + exact-objective polish on top basins
    polish_taus = [1e-4, 1e-5, 1e-6, 1e-7, 1e-8, 1e-9]
    polish_iters = [80, 100, 120, 120, 120, 120]
    exact_reserve = min(0.6, 0.35 * polish_reserve)

    top_basins.sort(key=lambda item: item[0])
    for _, b_u in top_basins[:5]:
        if remaining() <= exact_reserve:
            break
        u_sol, obj_sol = _projected_bfgs_continuation(
            inst, b_u, polish_taus, polish_iters, remaining=remaining, min_rem=exact_reserve
        )
        record_candidate(u_sol, obj_sol)

    # Exact nonsmooth polish on the best incumbent
    if remaining() > 0.05:
        u_pol, obj_pol = _exact_nelder_mead_polish(
            inst, best_u, rng, remaining=remaining, min_rem=0.05
        )
        if obj_pol < best_obj:
            best_obj = obj_pol
            best_u = u_pol.copy()

    ev_final = _evaluate_exact(inst, best_u)
    return _build_answer_from_eval(inst, ev_final)


def _interval_mul(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    return min(p1, p2, p3, p4), max(p1, p2, p3, p4)


def _compute_rigorous_bounds(inst):
    J = inst["J"]
    T = inst["T"]
    S = inst["S"]
    d = inst["d"]
    A0 = inst["A0"]
    Bj = inst["Bj"]
    X_init = inst["X_init"]
    X_targ = inst["X_targ"]

    # Rigorous spectral norm upper bound on M_k^s(u) over u in [0, 1]^J
    rho = np.zeros((S, T), dtype=np.float64)
    if J <= 10:
        n_verts = 1 << J
        verts = np.zeros((n_verts, J), dtype=np.float64)
        for v in range(n_verts):
            for j in range(J):
                verts[v, j] = float((v >> j) & 1)
        for s in range(S):
            for k in range(T):
                max_nrm = 0.0
                for v in range(n_verts):
                    Mv = A0[s, k].copy()
                    for j in range(J):
                        if verts[v, j] > 0.5:
                            Mv = Mv + Bj[j, s, k]
                    nrm = float(np.linalg.norm(Mv, 2))
                    if nrm > max_nrm:
                        max_nrm = nrm
                rho[s, k] = max_nrm
    else:
        for s in range(S):
            for k in range(T):
                nrm = float(np.linalg.norm(A0[s, k], 2))
                for j in range(J):
                    nrm += float(np.linalg.norm(Bj[j, s, k], 2))
                rho[s, k] = nrm

    init_spec = float(np.linalg.norm(X_init, 2))
    init_frob = float(np.linalg.norm(X_init, "fro"))
    targ_frob = float(np.linalg.norm(X_targ, "fro"))

    spec_norm = np.zeros((S, T + 1), dtype=np.float64)
    frob_norm = np.zeros((S, T + 1), dtype=np.float64)
    spec_norm[:, 0] = init_spec
    frob_norm[:, 0] = init_frob
    for k in range(T):
        spec_norm[:, k + 1] = spec_norm[:, k] * rho[:, k]
        frob_norm[:, k + 1] = frob_norm[:, k] * rho[:, k]

    # Elementwise interval propagation intersected with spectral norm bound
    R_lb = np.zeros((S, T + 1, d, d), dtype=np.float64)
    R_ub = np.zeros((S, T + 1, d, d), dtype=np.float64)
    Q_lb = np.zeros((S, T + 1, d, d), dtype=np.float64)
    Q_ub = np.zeros((S, T + 1, d, d), dtype=np.float64)
    R_lb[:, 0] = X_init.real[None, :, :]
    R_ub[:, 0] = X_init.real[None, :, :]
    Q_lb[:, 0] = X_init.imag[None, :, :]
    Q_ub[:, 0] = X_init.imag[None, :, :]

    pad = 1e-5
    for s in range(S):
        for k in range(T):
            M_re_lo = A0[s, k].real.copy()
            M_re_hi = A0[s, k].real.copy()
            M_im_lo = A0[s, k].imag.copy()
            M_im_hi = A0[s, k].imag.copy()
            for j in range(J):
                M_re_lo += np.minimum(0.0, Bj[j, s, k].real)
                M_re_hi += np.maximum(0.0, Bj[j, s, k].real)
                M_im_lo += np.minimum(0.0, Bj[j, s, k].imag)
                M_im_hi += np.maximum(0.0, Bj[j, s, k].imag)

            lim = spec_norm[s, k + 1] * (1.0 + pad) + pad
            for a in range(d):
                for b in range(d):
                    r_lo, r_hi = 0.0, 0.0
                    q_lo, q_hi = 0.0, 0.0
                    for c_idx in range(d):
                        lo1, hi1 = _interval_mul(
                            M_re_lo[a, c_idx], M_re_hi[a, c_idx],
                            R_lb[s, k, c_idx, b], R_ub[s, k, c_idx, b],
                        )
                        lo2, hi2 = _interval_mul(
                            M_im_lo[a, c_idx], M_im_hi[a, c_idx],
                            Q_lb[s, k, c_idx, b], Q_ub[s, k, c_idx, b],
                        )
                        r_lo += lo1 - hi2
                        r_hi += hi1 - lo2

                        lo3, hi3 = _interval_mul(
                            M_re_lo[a, c_idx], M_re_hi[a, c_idx],
                            Q_lb[s, k, c_idx, b], Q_ub[s, k, c_idx, b],
                        )
                        lo4, hi4 = _interval_mul(
                            M_im_lo[a, c_idx], M_im_hi[a, c_idx],
                            R_lb[s, k, c_idx, b], R_ub[s, k, c_idx, b],
                        )
                        q_lo += lo3 + lo4
                        q_hi += hi3 + hi4

                    R_lb[s, k + 1, a, b] = max(-lim, r_lo - pad)
                    R_ub[s, k + 1, a, b] = min(lim, r_hi + pad)
                    Q_lb[s, k + 1, a, b] = max(-lim, q_lo - pad)
                    Q_ub[s, k + 1, a, b] = min(lim, q_hi + pad)

    c_lb = np.zeros(S, dtype=np.float64)
    c_ub = np.zeros(S, dtype=np.float64)
    g_lb = np.zeros(S, dtype=np.float64)
    g_ub = np.zeros(S, dtype=np.float64)
    m_ub = np.zeros(S, dtype=np.float64)
    for s in range(S):
        um = targ_frob * frob_norm[s, T] * (1.0 + pad) + pad
        clo, chi = 0.0, 0.0
        glo, ghi = 0.0, 0.0
        for a in range(d):
            for b in range(d):
                pr = float(X_targ[a, b].real)
                pi = float(X_targ[a, b].imag)
                lo1, hi1 = _interval_mul(pr, pr, R_lb[s, T, a, b], R_ub[s, T, a, b])
                lo2, hi2 = _interval_mul(pi, pi, Q_lb[s, T, a, b], Q_ub[s, T, a, b])
                clo += lo1 + lo2
                chi += hi1 + hi2

                lo3, hi3 = _interval_mul(pr, pr, Q_lb[s, T, a, b], Q_ub[s, T, a, b])
                lo4, hi4 = _interval_mul(pi, pi, R_lb[s, T, a, b], R_ub[s, T, a, b])
                glo += lo3 - hi4
                ghi += hi3 - lo4

        c_lb[s] = max(-um, clo - pad)
        c_ub[s] = min(um, chi + pad)
        g_lb[s] = max(-um, glo - pad)
        g_ub[s] = min(um, ghi + pad)
        m_box = math.hypot(max(abs(c_lb[s]), abs(c_ub[s])), max(abs(g_lb[s]), abs(g_ub[s])))
        m_ub[s] = min(um, m_box * (1.0 + pad) + pad)

    return {
        "frob_norm": frob_norm,
        "R_lb": R_lb,
        "R_ub": R_ub,
        "Q_lb": Q_lb,
        "Q_ub": Q_ub,
        "c_lb": c_lb,
        "c_ub": c_ub,
        "g_lb": g_lb,
        "g_ub": g_ub,
        "m_ub": m_ub,
    }


def build_model(data):
    inst = _prepare_instance(data)
    bnds = _compute_rigorous_bounds(inst)

    J = inst["J"]
    T = inst["T"]
    S = inst["S"]
    d = inst["d"]
    alpha = inst["alpha"]
    eta = inst["eta"]
    theta = inst["theta"]
    p = inst["p"]
    A0 = inst["A0"]
    Bj = inst["Bj"]
    X_init = inst["X_init"]
    X_targ = inst["X_targ"]

    model = gp.Model("quantum_control_cvar")
    model.Params.NonConvex = 2

    # Control variables u[j, k] in [0, 1]
    u = {}
    for j in range(J):
        for k in range(T):
            u[j, k] = model.addVar(lb=0.0, ub=1.0, name=f"u_{j}_{k}")

    # State real and imaginary variables for k = 1 .. T
    R = {}
    Q = {}
    for s in range(S):
        for k in range(1, T + 1):
            for a in range(d):
                for b in range(d):
                    R[s, k, a, b] = model.addVar(
                        lb=float(bnds["R_lb"][s, k, a, b]),
                        ub=float(bnds["R_ub"][s, k, a, b]),
                        name=f"R_{s}_{k}_{a}_{b}",
                    )
                    Q[s, k, a, b] = model.addVar(
                        lb=float(bnds["Q_lb"][s, k, a, b]),
                        ub=float(bnds["Q_ub"][s, k, a, b]),
                        name=f"Q_{s}_{k}_{a}_{b}",
                    )

    # Terminal trace, modulus, and loss variables
    c_var = {}
    g_var = {}
    m_var = {}
    F_var = {}
    F_lb_all = []
    for s in range(S):
        c_var[s] = model.addVar(lb=float(bnds["c_lb"][s]), ub=float(bnds["c_ub"][s]), name=f"tr_re_{s}")
        g_var[s] = model.addVar(lb=float(bnds["g_lb"][s]), ub=float(bnds["g_ub"][s]), name=f"tr_im_{s}")
        m_var[s] = model.addVar(lb=0.0, ub=float(bnds["m_ub"][s]), name=f"tr_abs_{s}")
        f_lo = 1.0 - float(bnds["m_ub"][s]) / float(d) - 1e-5
        F_lb_all.append(f_lo)
        F_var[s] = model.addVar(lb=f_lo, ub=1.0 + 1e-5, name=f"F_{s}")

    zeta_lb = min(F_lb_all) - 1e-4
    zeta_ub = 1.0 + 1e-4
    zeta = model.addVar(lb=zeta_lb, ub=zeta_ub, name="zeta")

    r_var = {}
    for s in range(S):
        r_var[s] = model.addVar(lb=0.0, ub=max(1.0, zeta_ub - zeta_lb + 1.0), name=f"r_{s}")

    F_C = model.addVar(lb=zeta_lb - 1.0, ub=zeta_ub + (zeta_ub - zeta_lb + 1.0) / eta, name="F_C")

    sos_dev = {}
    for k in range(T):
        sos_dev[k] = model.addVar(lb=-1.0, ub=float(J) - 1.0, name=f"sos_dev_{k}")

    # Evolution constraints: Step k = 1 (purely linear in u[:, 0])
    for s in range(S):
        C0 = A0[s, 0] @ X_init
        Cj = [Bj[j, s, 0] @ X_init for j in range(J)]
        for a in range(d):
            for b in range(d):
                lin_re = float(C0[a, b].real) + gp.quicksum(
                    float(Cj[j][a, b].real) * u[j, 0]
                    for j in range(J)
                    if abs(Cj[j][a, b].real) > 1e-15
                )
                lin_im = float(C0[a, b].imag) + gp.quicksum(
                    float(Cj[j][a, b].imag) * u[j, 0]
                    for j in range(J)
                    if abs(Cj[j][a, b].imag) > 1e-15
                )
                model.addConstr(R[s, 1, a, b] == lin_re, name=f"evol_re_{s}_1_{a}_{b}")
                model.addConstr(Q[s, 1, a, b] == lin_im, name=f"evol_im_{s}_1_{a}_{b}")

    # Evolution constraints: Steps k = 2 .. T (bilinear in u[:, k-1] and X_{k-1}^s)
    for s in range(S):
        for k in range(2, T + 1):
            k_idx = k - 1
            for a in range(d):
                for b in range(d):
                    rhs_re = gp.QuadExpr()
                    rhs_im = gp.QuadExpr()
                    for c_idx in range(d):
                        ar = float(A0[s, k_idx, a, c_idx].real)
                        ai = float(A0[s, k_idx, a, c_idx].imag)
                        if abs(ar) > 1e-15:
                            rhs_re.addTerms(ar, R[s, k - 1, c_idx, b])
                            rhs_im.addTerms(ar, Q[s, k - 1, c_idx, b])
                        if abs(ai) > 1e-15:
                            rhs_re.addTerms(-ai, Q[s, k - 1, c_idx, b])
                            rhs_im.addTerms(ai, R[s, k - 1, c_idx, b])
                    for j in range(J):
                        ujk = u[j, k_idx]
                        for c_idx in range(d):
                            br = float(Bj[j, s, k_idx, a, c_idx].real)
                            bi = float(Bj[j, s, k_idx, a, c_idx].imag)
                            if abs(br) > 1e-15:
                                rhs_re.addTerms(br, ujk, R[s, k - 1, c_idx, b])
                                rhs_im.addTerms(br, ujk, Q[s, k - 1, c_idx, b])
                            if abs(bi) > 1e-15:
                                rhs_re.addTerms(-bi, ujk, Q[s, k - 1, c_idx, b])
                                rhs_im.addTerms(bi, ujk, R[s, k - 1, c_idx, b])

                    if rhs_re.size() > 0:
                        model.addQConstr(R[s, k, a, b] == rhs_re, name=f"evol_re_{s}_{k}_{a}_{b}")
                    else:
                        model.addConstr(R[s, k, a, b] == rhs_re.getLinExpr(), name=f"evol_re_{s}_{k}_{a}_{b}")
                    if rhs_im.size() > 0:
                        model.addQConstr(Q[s, k, a, b] == rhs_im, name=f"evol_im_{s}_{k}_{a}_{b}")
                    else:
                        model.addConstr(Q[s, k, a, b] == rhs_im.getLinExpr(), name=f"evol_im_{s}_{k}_{a}_{b}")

    # Valid convex Frobenius norm bound on terminal states to strengthen relaxations
    for s in range(S):
        frob_sq_lim = (float(bnds["frob_norm"][s, T]) * (1.0 + 1e-5)) ** 2 + 1e-6
        model.addQConstr(
            gp.quicksum(
                R[s, T, a, b] * R[s, T, a, b] + Q[s, T, a, b] * Q[s, T, a, b]
                for a in range(d)
                for b in range(d)
            )
            <= frob_sq_lim,
            name=f"frob_T_{s}",
        )

    # Terminal trace, modulus, and scenario loss
    for s in range(S):
        model.addConstr(
            c_var[s]
            == gp.quicksum(
                float(X_targ[a, b].real) * R[s, T, a, b] + float(X_targ[a, b].imag) * Q[s, T, a, b]
                for a in range(d)
                for b in range(d)
            ),
            name=f"tr_re_def_{s}",
        )
        model.addConstr(
            g_var[s]
            == gp.quicksum(
                float(X_targ[a, b].real) * Q[s, T, a, b] - float(X_targ[a, b].imag) * R[s, T, a, b]
                for a in range(d)
                for b in range(d)
            ),
            name=f"tr_im_def_{s}",
        )
        model.addQConstr(
            m_var[s] * m_var[s] == c_var[s] * c_var[s] + g_var[s] * g_var[s],
            name=f"tr_abs_sq_{s}",
        )
        model.addConstr(F_var[s] == 1.0 - m_var[s] / float(d), name=f"F_def_{s}")
        model.addConstr(r_var[s] >= F_var[s] - zeta, name=f"r_excess_{s}")

    # CVaR definition
    model.addConstr(
        F_C == zeta + gp.quicksum(float(p[s]) * r_var[s] for s in range(S)) / eta,
        name="F_C_def",
    )

    # SOS1 deviation per time step
    for k in range(T):
        model.addConstr(
            sos_dev[k] == gp.quicksum(u[j, k] for j in range(J)) - 1.0,
            name=f"sos_dev_def_{k}",
        )

    # Objective: alpha * mean_loss + (1 - alpha) * F_C + theta * sum_k sos_dev[k]^2
    obj_expr = (
        alpha * gp.quicksum(float(p[s]) * F_var[s] for s in range(S))
        + (1.0 - alpha) * F_C
        + theta * gp.quicksum(sos_dev[k] * sos_dev[k] for k in range(T))
    )
    model.setObjective(obj_expr, gp.GRB.MINIMIZE)

    ctx = {
        "inst": inst,
        "u": u,
        "R": R,
        "Q": Q,
        "c": c_var,
        "g": g_var,
        "m": m_var,
        "F": F_var,
        "zeta": zeta,
        "r": r_var,
        "F_C": F_C,
        "sos_dev": sos_dev,
    }
    return model, ctx


def apply_start(model, ctx, data, answer):
    if not answer or "decisions" not in answer:
        return
    ctrl = answer["decisions"].get("control")
    if ctrl is None:
        return
    inst = ctx["inst"]
    u_arr = np.clip(np.asarray(ctrl, dtype=np.float64), 0.0, 1.0)
    ev = _evaluate_exact(inst, u_arr)

    J = inst["J"]
    T = inst["T"]
    S = inst["S"]
    d = inst["d"]

    for j in range(J):
        for k in range(T):
            ctx["u"][j, k].Start = float(ev["u"][j, k])

    X = ev["X"]
    for s in range(S):
        for k in range(1, T + 1):
            for a in range(d):
                for b in range(d):
                    ctx["R"][s, k, a, b].Start = float(X[s, k, a, b].real)
                    ctx["Q"][s, k, a, b].Start = float(X[s, k, a, b].imag)
        ctx["c"][s].Start = float(ev["z"][s].real)
        ctx["g"][s].Start = float(ev["z"][s].imag)
        ctx["m"][s].Start = float(ev["m"][s])
        ctx["F"][s].Start = float(ev["F"][s])
        ctx["r"][s].Start = float(ev["r"][s])

    ctx["zeta"].Start = float(ev["zeta"])
    ctx["F_C"].Start = float(ev["CVaR"])
    sos_diff = np.sum(ev["u"], axis=0) - 1.0
    for k in range(T):
        ctx["sos_dev"][k].Start = float(sos_diff[k])


def extract_solution(model, ctx, data):
    if model.SolCount == 0:
        return None
    inst = ctx["inst"]
    J = inst["J"]
    T = inst["T"]
    u_val = np.zeros((J, T), dtype=np.float64)
    for j in range(J):
        for k in range(T):
            u_val[j, k] = float(ctx["u"][j, k].X)
    ev = _evaluate_exact(inst, u_val)
    return _build_answer_from_eval(inst, ev)


def solution_value(data, answer):
    inst = _prepare_instance(data)
    dec = answer["decisions"]
    u_arr = np.asarray(dec["control"], dtype=np.float64)
    if np.any(u_arr < -1e-7) or np.any(u_arr > 1.0 + 1e-7):
        return float("inf")
    u_clamped = np.clip(u_arr, 0.0, 1.0)
    _, _, _, _, F = _forward_simulate(inst, u_clamped)

    zeta = float(dec["risk_threshold"])
    r = np.asarray(dec["risk_excess"], dtype=np.float64)
    if np.any(r < -1e-7) or np.any(r < F - zeta - 1e-7):
        _, r, cvar = _exact_cvar(F, inst["p"], inst["eta"])
    else:
        r_pos = np.maximum(0.0, np.maximum(r, F - zeta))
        cvar = zeta + float(np.dot(inst["p"], r_pos)) / inst["eta"]

    sos_diff = np.sum(u_clamped, axis=0) - 1.0
    sos_pen = float(np.dot(sos_diff, sos_diff))
    mean_loss = float(np.dot(inst["p"], F))
    return float(inst["alpha"] * mean_loss + (1.0 - inst["alpha"]) * cvar + inst["theta"] * sos_pen)
