import os
import sys
import json
import time
import math
import random
import hashlib
import heapq
import itertools

# Keep numerical libraries within the requested two-thread limit.
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "2")


def build_problem(instance):
    K = int(instance["K"])
    N = int(instance["N"])
    T = [int(x) for x in instance["T"]]
    D_raw = instance["D"]
    S = len(D_raw)
    D = [
        [[int(D_raw[w][k][n]) for n in range(N)] for k in range(K)]
        for w in range(S)
    ]

    ctw = instance["costs_times_two"]
    cW2 = int(ctw["W"])
    cL2 = int(ctw["L"])
    cI2 = int(ctw["I"])
    cR2 = int(ctw["R"])
    cO2 = int(ctw["O"])

    max_total_duration = 0
    for w in range(S):
        total = 0
        for k in range(K):
            for n in range(N):
                total += D[w][k][n]
        if total > max_total_duration:
            max_total_duration = total

    M = max(1, (max(T) if T else 0) + max_total_duration)

    cnt = 0

    a_idx = [[0] * N for _ in range(K)]
    for k in range(K):
        for n in range(N):
            a_idx[k][n] = cnt
            cnt += 1

    r_idx = [[[0] * N for _ in range(K)] for _ in range(S)]
    v_idx = [[[0] * N for _ in range(K)] for _ in range(S)]
    s_idx = [[[0] * N for _ in range(K)] for _ in range(S)]
    f_idx = [[0] * N for _ in range(S)]

    for w in range(S):
        for k in range(K):
            for n in range(N):
                r_idx[w][k][n] = cnt
                cnt += 1
        for k in range(K):
            for n in range(N):
                v_idx[w][k][n] = cnt
                cnt += 1
        for k in range(K):
            for n in range(N):
                s_idx[w][k][n] = cnt
                cnt += 1
        for n in range(N):
            f_idx[w][n] = cnt
            cnt += 1

    z_idx = [[[None] * N for _ in range(K)] for _ in range(S)]
    y_idx = [[[None] * N for _ in range(K)] for _ in range(S)]
    binary_indices = []

    for w in range(S):
        for k in range(K):
            for n in range(1, N):
                z_idx[w][k][n] = cnt
                binary_indices.append(cnt)
                cnt += 1

    for w in range(S):
        for k in range(1, K):
            for n in range(N):
                y_idx[w][k][n] = cnt
                binary_indices.append(cnt)
                cnt += 1

    nvar = cnt

    c = [0.0] * nvar
    constant = 0.0

    for w in range(S):
        # Ordinary waiting: cW * (s - r)
        for k in range(K):
            for n in range(N):
                c[s_idx[w][k][n]] += cW2
                c[r_idx[w][k][n]] -= cW2

        # Leisure waiting: cL * (r[k,n] - s[k,n-1] - D[k,n-1])
        for k in range(K):
            for n in range(1, N):
                c[r_idx[w][k][n]] += cL2
                c[s_idx[w][k][n - 1]] -= cL2
                constant -= cL2 * D[w][k][n - 1]

        # Ordinary idle: cI * (s - v)
        for k in range(K):
            for n in range(N):
                c[s_idx[w][k][n]] += cI2
                c[v_idx[w][k][n]] -= cI2

        # Usable/recoverable idle: cR * (v[k,n] - s[k-1,n] - D[k-1,n])
        for k in range(1, K):
            for n in range(N):
                c[v_idx[w][k][n]] += cR2
                c[s_idx[w][k - 1][n]] -= cR2
                constant -= cR2 * D[w][k - 1][n]

        # Overtime: cO * (f - T)
        for n in range(N):
            c[f_idx[w][n]] += cO2
            constant -= cO2 * T[n]

    lb = [0.0] * nvar
    ub = [float("inf")] * nvar

    for k in range(K):
        for n in range(N):
            ub[a_idx[k][n]] = float(T[n])

    # a[0][0] = 0
    lb[a_idx[0][0]] = 0.0
    ub[a_idx[0][0]] = 0.0

    for bi in binary_indices:
        lb[bi] = 0.0
        ub[bi] = 1.0

    # Rows are stored as (coefficient dictionary, lower bound, upper bound).
    rows = []

    def add_ge(coeffs, rhs):
        rows.append((coeffs, float(rhs), float("inf")))

    def add_le(coeffs, rhs):
        rows.append((coeffs, -float("inf"), float(rhs)))

    def add_eq(coeffs, rhs):
        rows.append((coeffs, float(rhs), float(rhs)))

    # Appointment monotonicity.
    for n in range(N):
        for k in range(1, K):
            add_ge({a_idx[k][n]: 1.0, a_idx[k - 1][n]: -1.0}, 0.0)

    for k in range(K):
        for n in range(1, N):
            add_ge({a_idx[k][n]: 1.0, a_idx[k][n - 1]: -1.0}, 0.0)

    for w in range(S):
        for k in range(K):
            for n in range(N):
                ri = r_idx[w][k][n]
                vi = v_idx[w][k][n]
                si = s_idx[w][k][n]
                ai = a_idx[k][n]

                # Readiness at first station equals appointment.
                if n == 0:
                    add_eq({ri: 1.0, ai: -1.0}, 0.0)
                else:
                    add_ge({ri: 1.0, ai: -1.0}, 0.0)
                    prev_s = s_idx[w][k][n - 1]
                    add_ge({ri: 1.0, prev_s: -1.0}, D[w][k][n - 1])

                # Server availability for the first patient equals appointment.
                if k == 0:
                    add_eq({vi: 1.0, ai: -1.0}, 0.0)
                else:
                    add_ge({vi: 1.0, ai: -1.0}, 0.0)
                    prev_s = s_idx[w][k - 1][n]
                    add_ge({vi: 1.0, prev_s: -1.0}, D[w][k - 1][n])

                # Service cannot start before either readiness or availability.
                add_ge({si: 1.0, ri: -1.0}, 0.0)
                add_ge({si: 1.0, vi: -1.0}, 0.0)

            # Readiness binary z at stations after the first.
            for n in range(1, N):
                ri = r_idx[w][k][n]
                ai = a_idx[k][n]
                prev_s = s_idx[w][k][n - 1]
                zi = z_idx[w][k][n]
                dprev = D[w][k][n - 1]

                # z=1: r=a and r<=prev+M
                # z=0: r=prev and r<=a+M
                # Combined with r>=a and r>=prev these are exact.
                add_le({ri: 1.0, ai: -1.0, zi: float(M)}, float(M))
                add_le({ri: 1.0, prev_s: -1.0, zi: -float(M)}, float(dprev))

        # Server-availability binaries y from the second patient onward.
        for k in range(1, K):
            for n in range(N):
                vi = v_idx[w][k][n]
                ai = a_idx[k][n]
                prev_s = s_idx[w][k - 1][n]
                yi = y_idx[w][k][n]
                dprev = D[w][k - 1][n]

                # y=1: v=a and v<=prev+M
                # y=0: v=prev and v<=a+M
                add_le({vi: 1.0, ai: -1.0, yi: float(M)}, float(M))
                add_le({vi: 1.0, prev_s: -1.0, yi: -float(M)}, float(dprev))

        # Station end-of-work.
        for n in range(N):
            fi = f_idx[w][n]
            add_ge({fi: 1.0}, float(T[n]))
            last_s = s_idx[w][K - 1][n]
            add_ge({fi: 1.0, last_s: -1.0}, float(D[w][K - 1][n]))

    return {
        "K": K,
        "N": N,
        "S": S,
        "T": T,
        "D": D,
        "M": M,
        "cW2": cW2,
        "cL2": cL2,
        "cI2": cI2,
        "cR2": cR2,
        "cO2": cO2,
        "nvar": nvar,
        "a_idx": a_idx,
        "r_idx": r_idx,
        "v_idx": v_idx,
        "s_idx": s_idx,
        "f_idx": f_idx,
        "z_idx": z_idx,
        "y_idx": y_idx,
        "binary_indices": binary_indices,
        "c": c,
        "constant": constant,
        "lb": lb,
        "ub": ub,
        "rows": rows,
    }


def evaluate_appointments(p, a, details=False):
    K = p["K"]
    N = p["N"]
    S = p["S"]
    T = p["T"]
    D = p["D"]
    cW2 = p["cW2"]
    cL2 = p["cL2"]
    cI2 = p["cI2"]
    cR2 = p["cR2"]
    cO2 = p["cO2"]

    total2 = 0
    scenario_details = [] if details else None

    for w in range(S):
        r = [[0] * N for _ in range(K)]
        v = [[0] * N for _ in range(K)]
        s = [[0] * N for _ in range(K)]

        for k in range(K):
            for n in range(N):
                if n == 0:
                    rv = a[k][0]
                else:
                    prev_completion = s[k][n - 1] + D[w][k][n - 1]
                    rv = a[k][n] if a[k][n] >= prev_completion else prev_completion
                r[k][n] = rv

                if k == 0:
                    vv = a[0][n]
                else:
                    prev_completion = s[k - 1][n] + D[w][k - 1][n]
                    vv = a[k][n] if a[k][n] >= prev_completion else prev_completion
                v[k][n] = vv

                s[k][n] = rv if rv >= vv else vv

        f = [0] * N
        for n in range(N):
            completion = s[K - 1][n] + D[w][K - 1][n]
            f[n] = T[n] if T[n] >= completion else completion

        W_arr = [0] * K
        L_arr = [0] * K
        for k in range(K):
            sw = 0
            for n in range(N):
                sw += s[k][n] - r[k][n]
            W_arr[k] = sw

            sl = 0
            for n in range(1, N):
                sl += r[k][n] - (s[k][n - 1] + D[w][k][n - 1])
            L_arr[k] = sl

        I_arr = [0] * N
        R_arr = [0] * N
        O_arr = [0] * N
        for n in range(N):
            si_idle = 0
            for k in range(K):
                si_idle += s[k][n] - v[k][n]
            I_arr[n] = si_idle

            sr = 0
            for k in range(1, K):
                sr += v[k][n] - (s[k - 1][n] + D[w][k - 1][n])
            R_arr[n] = sr

            O_arr[n] = f[n] - T[n]

        sumW = sum(W_arr)
        sumL = sum(L_arr)
        sumI = sum(I_arr)
        sumR = sum(R_arr)
        sumO = sum(O_arr)

        cost2 = (
            cW2 * sumW
            + cL2 * sumL
            + cI2 * sumI
            + cR2 * sumR
            + cO2 * sumO
        )
        total2 += cost2

        if details:
            z = [[0] * N for _ in range(K)]
            y = [[0] * N for _ in range(K)]
            for k in range(K):
                for n in range(1, N):
                    if r[k][n] == a[k][n]:
                        z[k][n] = 1
            for k in range(1, K):
                for n in range(N):
                    if v[k][n] == a[k][n]:
                        y[k][n] = 1

            scenario_details.append({
                "r": r,
                "v": v,
                "s": s,
                "f": f,
                "z": z,
                "y": y,
                "W": W_arr,
                "L": L_arr,
                "I": I_arr,
                "R": R_arr,
                "O": O_arr,
            })

    return total2, scenario_details


def is_valid_appointments(p, a):
    K = p["K"]
    N = p["N"]
    T = p["T"]

    for k in range(K):
        for n in range(N):
            val = a[k][n]
            if val < 0 or val > T[n]:
                return False
            if n > 0 and val < a[k][n - 1]:
                return False
            if k > 0 and val < a[k - 1][n]:
                return False

    return a[0][0] == 0


def candidates_from_point(p, values, max_combinations=20000):
    K = p["K"]
    N = p["N"]
    T = p["T"]
    a_idx = p["a_idx"]

    options = []
    for k in range(K):
        for n in range(N):
            if k == 0 and n == 0:
                options.append([0])
                continue
            v = float(values[a_idx[k][n]])
            vals = set()
            fv = math.floor(v)
            cv = math.ceil(v)
            rv = int(round(v))
            for x in (fv, cv, rv, rv - 1, rv + 1):
                xi = int(x)
                if xi < 0:
                    xi = 0
                if xi > T[n]:
                    xi = T[n]
                vals.add(xi)
            options.append(sorted(vals))

    product_size = 1
    for op in options:
        product_size *= max(1, len(op))

    candidates = []

    if product_size <= max_combinations:
        for flat in itertools.product(*options):
            mat = [[0] * N for _ in range(K)]
            pos = 0
            for k in range(K):
                for n in range(N):
                    mat[k][n] = int(flat[pos])
                    pos += 1
            if is_valid_appointments(p, mat):
                candidates.append(mat)
    else:
        mat = [[0] * N for _ in range(K)]
        for k in range(K):
            for n in range(N):
                v = int(round(float(values[a_idx[k][n]])))
                v = max(0, min(T[n], v))
                mat[k][n] = v
        mat[0][0] = 0
        if is_valid_appointments(p, mat):
            candidates.append(mat)

        # Single-coordinate alternatives around the rounded point.
        for k in range(K):
            for n in range(N):
                if k == 0 and n == 0:
                    continue
                base = mat[k][n]
                for nv in (base - 1, base + 1):
                    if nv < 0 or nv > T[n]:
                        continue
                    alt = [row[:] for row in mat]
                    alt[k][n] = nv
                    if is_valid_appointments(p, alt):
                        candidates.append(alt)

    if not candidates:
        # Guaranteed feasible in this empirical case.
        mat = [[0] * N for _ in range(K)]
        candidates.append(mat)

    return candidates


def local_search(p, a, deadline):
    K = p["K"]
    N = p["N"]
    T = p["T"]

    cur = [row[:] for row in a]
    best_total, _ = evaluate_appointments(p, cur, False)

    direction = 0
    while time.monotonic() < deadline:
        coords = [(k, n) for k in range(K) for n in range(N)]
        if direction % 2 == 1:
            coords.reverse()
        direction += 1

        improved = False

        for k, n in coords:
            if time.monotonic() >= deadline:
                break
            if k == 0 and n == 0:
                continue

            lo = 0
            if k > 0:
                lo = max(lo, cur[k - 1][n])
            if n > 0:
                lo = max(lo, cur[k][n - 1])

            hi = T[n]
            if k + 1 < K:
                hi = min(hi, cur[k + 1][n])
            if n + 1 < N:
                hi = min(hi, cur[k][n + 1])

            if lo > hi:
                continue

            old_val = cur[k][n]
            best_val = old_val
            best_here = best_total

            for val in range(lo, hi + 1):
                if val == old_val:
                    continue
                cur[k][n] = val
                t2, _ = evaluate_appointments(p, cur, False)
                if t2 < best_here:
                    best_here = t2
                    best_val = val

            cur[k][n] = best_val
            if best_here < best_total:
                best_total = best_here
                improved = True

        if not improved:
            break

    return cur, best_total


def random_feasible_appointments(p):
    K = p["K"]
    N = p["N"]
    T = p["T"]

    a = [[0] * N for _ in range(K)]
    for n in range(N):
        for k in range(K):
            if k == 0 and n == 0:
                a[k][n] = 0
                continue
            lo = 0
            if k > 0:
                lo = max(lo, a[k - 1][n])
            if n > 0:
                lo = max(lo, a[k][n - 1])
            hi = T[n]
            if lo > hi:
                return None
            a[k][n] = random.randint(lo, hi)
    return a


def heuristic_best(p, deadline, starts=16):
    K = p["K"]
    N = p["N"]

    best_a = [[0] * N for _ in range(K)]
    best_total, _ = evaluate_appointments(p, best_a, False)

    trial_starts = [best_a]
    random.seed(1234567)

    for _ in range(max(0, starts - 1)):
        if time.monotonic() >= deadline:
            break
        a = random_feasible_appointments(p)
        if a is not None:
            trial_starts.append(a)

    for a in trial_starts:
        if time.monotonic() >= deadline:
            break
        aa, t2 = local_search(p, a, deadline)
        if t2 < best_total:
            best_total = t2
            best_a = aa

    return best_a, best_total


def rows_to_arrays(np, rows, nvar):
    A_ub = []
    b_ub = []
    A_eq = []
    b_eq = []

    for coeffs, lo, hi in rows:
        row = np.zeros(nvar, dtype=float)
        for idx, val in coeffs.items():
            row[idx] += float(val)

        if lo == hi and math.isfinite(lo):
            A_eq.append(row)
            b_eq.append(float(lo))
        else:
            if math.isfinite(hi):
                A_ub.append(row)
                b_ub.append(float(hi))
            if math.isfinite(lo):
                A_ub.append(-row)
                b_ub.append(-float(lo))

    A_ub_arr = np.array(A_ub) if A_ub else None
    b_ub_arr = np.array(b_ub) if b_ub else None
    A_eq_arr = np.array(A_eq) if A_eq else None
    b_eq_arr = np.array(b_eq) if b_eq else None
    return A_ub_arr, b_ub_arr, A_eq_arr, b_eq_arr


def solve_with_scipy_milp(p, time_limit):
    try:
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
    except Exception:
        return None

    nvar = p["nvar"]
    rows = p["rows"]

    A = np.zeros((len(rows), nvar), dtype=float)
    cl = np.empty(len(rows), dtype=float)
    cu = np.empty(len(rows), dtype=float)

    for i, (coeffs, lo, hi) in enumerate(rows):
        for idx, val in coeffs.items():
            A[i, idx] += float(val)
        cl[i] = float(lo)
        cu[i] = float(hi)

    c_arr = np.array(p["c"], dtype=float)
    lb_arr = np.array(p["lb"], dtype=float)
    ub_arr = np.array(p["ub"], dtype=float)

    integrality = np.zeros(nvar, dtype=int)
    for bi in p["binary_indices"]:
        integrality[bi] = 1

    constraints = LinearConstraint(A, cl, cu)
    bounds = Bounds(lb_arr, ub_arr)

    options = {
        "time_limit": float(max(1.0, time_limit)),
        "mip_rel_gap": 0.0,
        "presolve": True,
    }

    try:
        res = milp(
            c=c_arr,
            integrality=integrality,
            bounds=bounds,
            constraints=constraints,
            options=options,
        )
    except Exception:
        try:
            res = milp(
                c=c_arr,
                integrality=integrality,
                bounds=bounds,
                constraints=constraints,
                options={"time_limit": float(max(1.0, time_limit))},
            )
        except Exception:
            return None

    if getattr(res, "x", None) is None:
        return None

    return [float(x) for x in res.x]


def solve_with_branch_and_bound(p, initial_best_a, initial_best_total, deadline):
    try:
        import numpy as np
        from scipy.optimize import linprog
    except Exception:
        return initial_best_a, initial_best_total

    nvar = p["nvar"]
    rows = p["rows"]
    A_ub, b_ub, A_eq, b_eq = rows_to_arrays(np, rows, nvar)

    c_arr = np.array(p["c"], dtype=float)
    base_lb = np.array(p["lb"], dtype=float)
    base_ub = np.array(p["ub"], dtype=float)
    binary_indices = p["binary_indices"]

    incumbent_a = [row[:] for row in initial_best_a]
    incumbent_total = float(initial_best_total)

    # -1 means not fixed; otherwise 0 or 1.
    initial_fixes = tuple([-1] * len(binary_indices))
    heap = []
    counter = 0

    def solve_node(fixes):
        lb = base_lb.copy()
        ub = base_ub.copy()
        for j, val in enumerate(fixes):
            if val >= 0:
                bi = binary_indices[j]
                lb[bi] = float(val)
                ub[bi] = float(val)

        bounds_list = [(float(lb[i]), float(ub[i])) for i in range(nvar)]
        try:
            res = linprog(
                c_arr,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=b_eq,
                bounds=bounds_list,
                method="highs",
            )
        except Exception:
            return None
        return res

    root_res = solve_node(initial_fixes)
    if root_res is None or not getattr(root_res, "success", False):
        return incumbent_a, incumbent_total

    root_lb = float(root_res.fun + p["constant"])
    heapq.heappush(heap, (root_lb, counter, initial_fixes))
    counter += 1

    max_nodes = 20000
    processed = 0

    while heap and processed < max_nodes and time.monotonic() < deadline:
        node_lb, _, fixes = heapq.heappop(heap)
        processed += 1

        if node_lb >= incumbent_total - 1e-7:
            continue

        res = solve_node(fixes)
        if res is None or not getattr(res, "success", False):
            continue

        total_lb = float(res.fun + p["constant"])
        if total_lb >= incumbent_total - 1e-7:
            continue

        x = res.x
        branch_pos = -1
        branch_frac = 0.0

        for j, bi in enumerate(binary_indices):
            if fixes[j] >= 0:
                continue
            val = float(x[bi])
            frac = min(val - math.floor(val), math.ceil(val) - val)
            if frac > 1e-5 and frac > branch_frac:
                branch_frac = frac
                branch_pos = j

        if branch_pos < 0:
            # Binary values integral; evaluate rounded appointments.
            K = p["K"]
            N = p["N"]
            T = p["T"]
            a_idx = p["a_idx"]

            cand = [[0] * N for _ in range(K)]
            for k in range(K):
                for n in range(N):
                    val = int(round(float(x[a_idx[k][n]])))
                    val = max(0, min(T[n], val))
                    cand[k][n] = val
            cand[0][0] = 0

            if not is_valid_appointments(p, cand):
                # Try small neighbor candidates.
                cs = candidates_from_point(p, x, max_combinations=256)
                best_local_total = None
                best_local_a = None
                for aa in cs:
                    t2, _ = evaluate_appointments(p, aa, False)
                    if best_local_total is None or t2 < best_local_total:
                        best_local_total = t2
                        best_local_a = aa
                if best_local_a is not None and best_local_total < incumbent_total:
                    incumbent_total = float(best_local_total)
                    incumbent_a = [row[:] for row in best_local_a]
                continue

            t2, _ = evaluate_appointments(p, cand, False)
            if t2 < incumbent_total:
                incumbent_total = float(t2)
                incumbent_a = cand
            continue

        # Branch on the most fractional binary.
        lp_val = float(x[binary_indices[branch_pos]])
        preferred = 1 if lp_val >= 0.5 else 0

        for val in (preferred, 1 - preferred):
            child = list(fixes)
            child[branch_pos] = val
            child_tuple = tuple(child)

            # Cheap lower-bound estimate is parent's lower bound; actual solve later.
            heapq.heappush(heap, (total_lb, counter, child_tuple))
            counter += 1

    return incumbent_a, incumbent_total


def main():
    start_monotonic = time.monotonic()

    if len(sys.argv) < 3:
        print("Usage: solver.py INSTANCE_JSON OUTPUT_JSON", file=sys.stderr)
        sys.exit(1)

    inst_path = sys.argv[1]
    out_path = sys.argv[2]

    seconds_left_raw = os.environ.get("ORTOPIA_SECONDS_LEFT", "1800")
    try:
        seconds_left = float(seconds_left_raw)
    except Exception:
        seconds_left = 1800.0

    # Reserve time for validation, local improvement, JSON export and exit.
    reserve = 20.0
    deadline = start_monotonic + max(5.0, seconds_left - reserve)

    with open(inst_path, "rb") as fh:
        instance_bytes = fh.read()
    sha256 = hashlib.sha256(instance_bytes).hexdigest()
    instance = json.loads(instance_bytes.decode("utf-8"))

    p = build_problem(instance)

    # Primary solver: mixed-integer linear programming.
    milp_time_limit = max(1.0, seconds_left - reserve - 5.0)
    solution_vector = solve_with_scipy_milp(p, milp_time_limit)

    best_a = None
    best_total2 = None

    if solution_vector is not None:
        candidates = candidates_from_point(p, solution_vector, max_combinations=20000)
        for cand in candidates:
            t2, _ = evaluate_appointments(p, cand, False)
            if best_total2 is None or t2 < best_total2:
                best_total2 = t2
                best_a = cand

    # Obtain a guaranteed-feasible heuristic incumbent if needed.
    if best_a is None:
        best_a, best_total2 = heuristic_best(p, deadline, starts=16)
    else:
        best_a, best_total2 = local_search(p, best_a, deadline)

    # If SciPy's MILP API was unavailable, try LP-based branch and bound.
    if solution_vector is None and time.monotonic() < deadline:
        heuristic_a, heuristic_total = best_a, best_total2
        bb_a, bb_total = solve_with_branch_and_bound(
            p, heuristic_a, heuristic_total, deadline
        )
        if bb_total < best_total2:
            best_a, best_total2 = bb_a, bb_total
            best_a, best_total2 = local_search(p, best_a, deadline)

    # Final safety check and one last local improvement.
    if not is_valid_appointments(p, best_a):
        best_a = [[0] * p["N"] for _ in range(p["K"])]
        best_total2, _ = evaluate_appointments(p, best_a, False)

    if time.monotonic() < deadline:
        best_a, best_total2 = local_search(p, best_a, deadline)

    # Recompute exact timings and costs from final appointments.
    final_total2, scenario_details = evaluate_appointments(p, best_a, True)

    objective = float(final_total2) / (2.0 * p["S"])

    decisions = {
        "a": [[int(x) for x in row] for row in best_a],
        "scenarios": scenario_details,
    }

    result = {
        "decisions": decisions,
        "instance_sha256": sha256,
        "objective": objective,
        "objective_doubled_scenario_sum": int(final_total2),
        "problem_id": instance.get("problem", ""),
        "units": {
            "appointments_and_times": "minutes",
            "objective": "expected cost in original cost units per scenario",
        },
    }

    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(result, fh, ensure_ascii=False, indent=2)


if __name__ == "__main__":
    main()
