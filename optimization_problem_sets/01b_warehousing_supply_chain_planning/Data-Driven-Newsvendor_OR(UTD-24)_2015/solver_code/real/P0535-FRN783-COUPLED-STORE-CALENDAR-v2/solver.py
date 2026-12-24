#!/usr/bin/env python3
"""
Standalone solver for P0535 (Blind Fresh-Retail Chain Distribution and Ordering).

Methodology:
  1. Exact forward/backward training-date subsequence alignment (including
     candidate-day averaging for ambiguous dates) and 2-way IPF separating
     store baselines, weekday seasonality (both arithmetic and holiday-robust
     day-IPF estimators), and city-wide daily shock factors.
  2. Multi-family Empirical Bayes predictive distribution modeling:
       - Generalized Tweedie-p store baseline estimation (Poisson/IPF p=1,
         Compound Poisson-Gamma p=1.5, Gamma p=2) with mean-preserving top-1
         outlier shrinkage, store-specific weekend and 7-weekday EB contrasts,
         mean-zero relative in-stock shift covariate (CV-gated), and both
         exact bias-corrected Log-Normal EB and constant-CV linear BLUP.
       - Nonparametric 2D (volume + dispersion) peer-pooled EB in two variants:
         (a) pooled ratio EB and (b) hurdle peer-EB combining volume-matched
         Beta-Binomial EB zero rates (with Poisson-Tweedie weekday scaling)
         and nonparametric positive peer shapes.
       - Parametric Hurdle-Gamma EB and Hurdle-LogNormal EB with Tweedie
         weekday dispersion scaling and midpoint-discretized exact CDFs.
       - Parametric Exact Compound Poisson-Gamma (Tweedie) EB.
       - Exact 5-point Gauss-Hermite multiplicative predictive uncertainty
         convolution and raw 3:1 empirical anchor.
  3. Store-schedule-weighted temporal cross-validation across binding and
     non-binding capacity regimes with exact fractional dual-threshold
     capacity interpolation, followed by out-of-fold multi-family simplex
     ensembling (vertex + pairwise weight transfers) and post-ensemble
     mean-preserving spread calibration.
  4. Exact multi-pass adaptive piecewise-linear LP via HiGHS (<=2 threads)
     with monotonic breakpoint refinement, KKT subdifferential global-
     optimality certification, and pure-NumPy exact convex-chain DP
     Lagrangian dual fallback.
  5. Feasibility-guaranteed integer rounding, exact repair, single/swap/
     cross-date/arbitrary-length tight-ramp block integer polishing, and
     independent strict constraint verification.
"""

import os

# Limit BLAS / OpenMP / HiGHS threads to at most 2 before importing numpy/scipy
for _env_var in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ.setdefault(_env_var, "2")

import datetime
import hashlib
import heapq
import json
import math
import sys
import time
from collections import defaultdict

import numpy as np

try:
    import highspy  # type: ignore

    HAS_HIGHSPY = True
except Exception:
    HAS_HIGHSPY = False

try:
    from scipy import sparse
    from scipy.optimize import linprog

    HAS_SCIPY = True
except Exception:
    HAS_SCIPY = False

try:
    from scipy.special import erfc as scipy_erfc
    from scipy.special import gammainc as scipy_gammainc

    HAS_SCIPY_SPECIAL = True
except Exception:
    HAS_SCIPY_SPECIAL = False


# =============================================================================
# Constants: Ratio histogram grid & exact 5-point standard-normal Gauss-Hermite
# =============================================================================


def _build_ratio_bins():
    edges = np.concatenate(
        [
            np.array([0.0]),
            np.linspace(0.02, 3.0, 150),
            np.linspace(3.05, 5.0, 40),
            np.linspace(5.2, 9.0, 20),
        ]
    )
    centers = np.empty(len(edges), dtype=np.float64)
    centers[0] = 0.0
    centers[1:] = 0.5 * (edges[:-1] + edges[1:])
    return edges, centers


RATIO_EDGES, RATIO_CENTERS = _build_ratio_bins()
N_RATIO_BINS = len(RATIO_CENTERS)

_SQRT10 = math.sqrt(10.0)
GH_Z = np.array(
    [
        -math.sqrt(5.0 + _SQRT10),
        -math.sqrt(5.0 - _SQRT10),
        0.0,
        math.sqrt(5.0 - _SQRT10),
        math.sqrt(5.0 + _SQRT10),
    ],
    dtype=np.float64,
)
GH_W = np.array(
    [
        (7.0 - 2.0 * _SQRT10) / 60.0,
        (7.0 + 2.0 * _SQRT10) / 60.0,
        8.0 / 15.0,
        (7.0 + 2.0 * _SQRT10) / 60.0,
        (7.0 - 2.0 * _SQRT10) / 60.0,
    ],
    dtype=np.float64,
)


# =============================================================================
# Data loading, exact training-date alignment & problem structures
# =============================================================================


def load_instance(instance_path: str):
    with open(instance_path, "rb") as f:
        raw_bytes = f.read()
    instance_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    inst = json.loads(raw_bytes.decode("utf-8"))
    return inst, instance_sha256


def align_history_to_dates(history, training_dates):
    """
    Exact forward/backward subsequence alignment of each store's chronological
    history [(wd, val), ...] onto training_dates.
    Returns:
      - obs_days: list of lists of int (-1 if exact date is ambiguous)
      - obs_day_ranges: list of lists of (lo_d, hi_d) tuples (-1, -1 if unmatched)
      - obs_folds: list of lists of int in [0, n_folds - 1]
      - train_wds: np.ndarray of weekday per training date
      - n_folds: int
      - fold_day_counts: list of int (calendar days per fold)
    """
    S = len(history)
    T = len(training_dates)
    if T > 0:
        train_wds = np.array(
            [datetime.date.fromisoformat(d).weekday() for d in training_dates],
            dtype=np.int32,
        )
        n_folds = max(2, min(4, (T + 6) // 7))
        wd0 = int(train_wds[0])
        fold_day_counts = [0] * n_folds
        for d in range(T):
            fold_day_counts[min(n_folds - 1, d // 7)] += 1
    else:
        train_wds = np.empty(0, dtype=np.int32)
        n_folds = 3
        wd0 = 3
        fold_day_counts = [7] * n_folds

    obs_days = [[] for _ in range(S)]
    obs_day_ranges = [[] for _ in range(S)]
    obs_folds = [[] for _ in range(S)]

    for si in range(S):
        obs = history[si]
        k = len(obs)
        if k == 0:
            continue

        matched = False
        if T > 0:
            lo_d = [0] * k
            pos = 0
            ok_f = True
            for j in range(k):
                w = obs[j][0]
                while pos < T and int(train_wds[pos]) != w:
                    pos += 1
                if pos >= T:
                    ok_f = False
                    break
                lo_d[j] = pos
                pos += 1

            hi_d = [0] * k
            pos = T - 1
            ok_b = ok_f
            if ok_b:
                for j in range(k - 1, -1, -1):
                    w = obs[j][0]
                    while pos >= 0 and int(train_wds[pos]) != w:
                        pos -= 1
                    if pos < 0:
                        ok_b = False
                        break
                    hi_d[j] = pos
                    pos -= 1

            if ok_b:
                matched = True
                days_s = []
                ranges_s = []
                folds_s = []
                for j in range(k):
                    ranges_s.append((lo_d[j], hi_d[j]))
                    if lo_d[j] == hi_d[j]:
                        days_s.append(lo_d[j])
                        folds_s.append(min(n_folds - 1, lo_d[j] // 7))
                    else:
                        days_s.append(-1)
                        mid_d = (lo_d[j] + hi_d[j]) // 2
                        folds_s.append(min(n_folds - 1, mid_d // 7))
                obs_days[si] = days_s
                obs_day_ranges[si] = ranges_s
                obs_folds[si] = folds_s

        if not matched:
            obs_days[si] = [-1] * k
            obs_day_ranges[si] = [(-1, -1)] * k
            wk = 0
            prev_pos = -1
            wk_list = []
            for wd, _val in obs:
                p = (wd - wd0) % 7
                if prev_pos >= 0 and p <= prev_pos:
                    wk += 1
                wk_list.append(min(n_folds - 1, wk))
                prev_pos = p
            if wk_list and max(wk_list) == n_folds - 1:
                obs_folds[si] = wk_list
            else:
                obs_folds[si] = [idx % n_folds for idx in range(k)]

    return (
        obs_days,
        obs_day_ranges,
        obs_folds,
        train_wds,
        n_folds,
        fold_day_counts,
    )


def prepare_problem_structures(inst: dict):
    short_cost = float(inst.get("short", 3))
    over_cost = float(inst.get("over", 1))
    ticks_per_unit = int(inst.get("ticks_per_unit", 100))
    max_tick = int(inst.get("max_tick", 1000))
    ramp_ticks = int(inst.get("ramp_ticks", 60))

    schedule = inst["schedule"]
    n = len(schedule)

    history_raw = inst.get("history", {})
    store_set = set(str(k) for k in history_raw.keys())
    for sid, _d, _w in schedule:
        store_set.add(str(sid))

    def _store_sort_key(s: str):
        return (0, int(s)) if s.isdigit() else (1, s)

    stores = sorted(store_set, key=_store_sort_key)
    store_to_idx = {s: idx for idx, s in enumerate(stores)}
    S = len(stores)

    history = [[] for _ in range(S)]
    for s_key, entries in history_raw.items():
        si = store_to_idx[str(s_key)]
        history[si] = [(int(wd), float(val)) for wd, val in entries]

    training_dates = inst.get("training_dates", [])
    (
        obs_days,
        obs_day_ranges,
        obs_folds,
        train_wds,
        n_folds,
        fold_day_counts,
    ) = align_history_to_dates(history, training_dates)

    all_dates = sorted(
        set(d for _s, d, _w in schedule)
        | set(inst.get("capacity_ticks", {}).keys())
    )
    date_to_idx = {d: idx for idx, d in enumerate(all_dates)}
    date_ordinals = {
        d: datetime.date.fromisoformat(d).toordinal() for d in all_dates
    }

    sched_store = np.empty(n, dtype=np.int32)
    sched_date = np.empty(n, dtype=np.int32)
    sched_wd = np.empty(n, dtype=np.int32)

    date_items = [[] for _ in range(len(all_dates))]
    store_items_raw = [[] for _ in range(S)]

    for i, (sid, d_str, wd) in enumerate(schedule):
        si = store_to_idx[str(sid)]
        di = date_to_idx[d_str]
        w = int(wd)
        o = date_ordinals[d_str]
        sched_store[i] = si
        sched_date[i] = di
        sched_wd[i] = w
        date_items[di].append(i)
        store_items_raw[si].append((d_str, i, o, w))

    # Chronological store chains, store schedule counts, and exact kernel pi
    store_chains = []
    sched_store_counts = np.zeros(S, dtype=np.float64)
    pi = np.zeros((n, 7), dtype=np.float64)

    for si in range(S):
        items = store_items_raw[si]
        items.sort(key=lambda x: (x[0], x[1]))
        chain = [x[1] for x in items]
        store_chains.append(chain)
        sched_store_counts[si] = float(len(items))
        if not items:
            continue
        ords = np.array([x[2] for x in items], dtype=np.int32)
        wds = np.array([x[3] for x in items], dtype=np.int32)
        for _d_str, idx_i, t_ord, t_wd in items:
            dist = np.abs(t_ord - ords)
            base_w = np.maximum(1, 100 - dist).astype(np.float64)
            w_vec = base_w * np.where(wds == t_wd, 3.0, 1.0)
            wd_sum = np.bincount(wds, weights=w_vec, minlength=7)
            total = wd_sum.sum()
            if total > 0.0:
                pi[idx_i] = wd_sum / total
            else:
                pi[idx_i, :] = 1.0 / 7.0

    cap_dict = inst.get("capacity_ticks", {})
    daily_caps = []
    for d_str, cap in cap_dict.items():
        if d_str in date_to_idx:
            daily_caps.append((date_to_idx[d_str], int(cap)))

    rolling_caps = []
    total_roll_cap = 0
    total_roll_cnt = 0
    for window_dates, cap in inst.get("rolling", []):
        d_idxs = [date_to_idx[d] for d in window_dates if d in date_to_idx]
        cap_i = int(cap)
        rolling_caps.append((d_idxs, cap_i))
        cnt = sum(len(date_items[di]) for di in d_idxs)
        total_roll_cap += cap_i
        total_roll_cnt += cnt

    avg_rolling_cap = (
        float(total_roll_cap) / float(total_roll_cnt)
        if total_roll_cnt > 0
        else float(max_tick)
    )

    n_train_days = max(1, len(training_dates))
    n_sched_days = max(1, len(all_dates))
    full_train_rates = np.array(
        [len(history[si]) / float(n_train_days) for si in range(S)],
        dtype=np.float64,
    )
    full_target_rates = sched_store_counts / float(n_sched_days)

    return {
        "n": n,
        "S": S,
        "stores": stores,
        "history": history,
        "obs_days": obs_days,
        "obs_day_ranges": obs_day_ranges,
        "obs_folds": obs_folds,
        "train_wds": train_wds,
        "n_train_days": len(training_dates),
        "n_folds": n_folds,
        "fold_day_counts": fold_day_counts,
        "full_train_rates": full_train_rates,
        "full_target_rates": full_target_rates,
        "all_dates": all_dates,
        "date_to_idx": date_to_idx,
        "sched_store": sched_store,
        "sched_date": sched_date,
        "sched_wd": sched_wd,
        "sched_store_counts": sched_store_counts,
        "date_items": date_items,
        "store_chains": store_chains,
        "pi": pi,
        "daily_caps": daily_caps,
        "rolling_caps": rolling_caps,
        "avg_rolling_cap": avg_rolling_cap,
        "short_cost": short_cost,
        "over_cost": over_cost,
        "ticks_per_unit": ticks_per_unit,
        "max_tick": max_tick,
        "ramp_ticks": ramp_ticks,
    }


# =============================================================================
# Statistical modeling: 2-Way IPF (Arithmetic & Holiday-Robust) + Multi-Family EB
# =============================================================================


def fit_weekday_and_day_factors(history_list, obs_days_list, train_wds):
    """
    Fit:
      1. alpha_arith (len 7): 2-way multiplicative IPF on (store, wd).
      2. delta_d (len T): 2-way multiplicative IPF on (store, exact_day).
      3. alpha_rob (len 7): holiday/shock-robust weekday factors derived from
         delta_d (median/geometric blend across weeks).
      4. eta_arith (len T) and eta_rob (len T): city-wide daily shock factors
         delta_d / alpha[wd(d)] for missingness selection-bias correction.
    """
    S = len(history_list)
    T = len(train_wds)
    alpha_arith = np.ones(7, dtype=np.float64)
    alpha_rob = np.ones(7, dtype=np.float64)
    eta_arith = np.ones(max(T, 1), dtype=np.float64)
    eta_rob = np.ones(max(T, 1), dtype=np.float64)

    s_arr = []
    w_arr = []
    y_arr = []
    d_arr = []
    for si, (obs, days) in enumerate(zip(history_list, obs_days_list)):
        for (wd, val), d in zip(obs, days):
            s_arr.append(si)
            w_arr.append(wd)
            y_arr.append(val)
            d_arr.append(d)

    if not y_arr:
        return alpha_arith, alpha_rob, eta_arith, eta_rob

    s_arr = np.asarray(s_arr, dtype=np.int32)
    w_arr = np.asarray(w_arr, dtype=np.int32)
    y_arr = np.asarray(y_arr, dtype=np.float64)
    d_arr = np.asarray(d_arr, dtype=np.int32)

    cap_hi = float(np.percentile(y_arr, 99.5))
    y_rob = np.minimum(y_arr, max(cap_hi, 1.0))

    # 1. Arithmetic (store, wd) IPF
    store_y_sum = np.bincount(s_arr, weights=y_rob, minlength=S)
    wd_y_sum = np.bincount(w_arr, weights=y_rob, minlength=7)
    for _ in range(24):
        denom_s = np.bincount(s_arr, weights=alpha_arith[w_arr], minlength=S)
        mu = np.where(
            denom_s > 1e-9, store_y_sum / np.maximum(denom_s, 1e-9), 0.0
        )
        denom_w = np.bincount(w_arr, weights=mu[s_arr], minlength=7)
        new_a = np.where(
            denom_w > 1e-9, wd_y_sum / np.maximum(denom_w, 1e-9), 1.0
        )
        m_a = float(np.mean(new_a))
        if m_a > 1e-9:
            alpha_arith = new_a / m_a
        else:
            alpha_arith = np.ones(7, dtype=np.float64)
            break
    alpha_arith = np.clip(alpha_arith, 0.35, 2.8)
    alpha_arith /= np.mean(alpha_arith)
    alpha_rob = alpha_arith.copy()

    # 2. Exact-day (store, day) IPF for city-wide daily shocks & robust weekday
    if T > 0:
        mask = d_arr >= 0
        if np.sum(mask) >= 50:
            sd = s_arr[mask]
            dd = d_arr[mask]
            yd = y_rob[mask]
            day_cnt = np.bincount(dd, minlength=T)
            active_days = day_cnt >= 5
            if np.sum(active_days) >= 7:
                delta_d = alpha_arith[train_wds].copy()
                store_yd_sum = np.bincount(sd, weights=yd, minlength=S)
                day_yd_sum = np.bincount(dd, weights=yd, minlength=T)
                for _ in range(25):
                    denom_s = np.bincount(sd, weights=delta_d[dd], minlength=S)
                    mu_d = np.where(
                        denom_s > 1e-9,
                        store_yd_sum / np.maximum(denom_s, 1e-9),
                        0.0,
                    )
                    denom_d = np.bincount(dd, weights=mu_d[sd], minlength=T)
                    new_d = np.where(
                        active_days & (denom_d > 1e-9),
                        day_yd_sum / np.maximum(denom_d, 1e-9),
                        delta_d,
                    )
                    mean_act = float(np.mean(new_d[active_days]))
                    if mean_act > 1e-9:
                        new_d[active_days] /= mean_act
                    delta_d = new_d

                # Robust weekday factors from exact-day delta_d
                a_r = alpha_arith.copy()
                for w in range(7):
                    w_mask = active_days & (train_wds == w)
                    vals = delta_d[w_mask]
                    vals = vals[vals > 1e-6]
                    if len(vals) >= 3:
                        g_mean = float(np.exp(np.mean(np.log(vals))))
                        med = float(np.median(vals))
                        a_r[w] = 0.5 * g_mean + 0.5 * med
                    elif len(vals) >= 1:
                        a_r[w] = float(np.exp(np.mean(np.log(vals))))
                a_r = np.clip(a_r, 0.35, 2.8)
                a_r /= np.mean(a_r)
                alpha_rob = a_r

                # Shock factors relative to arithmetic weekday (normalized per wd)
                ea = np.where(
                    active_days,
                    delta_d / np.maximum(alpha_arith[train_wds], 1e-6),
                    1.0,
                )
                ea = np.clip(ea, 0.5, 2.0)
                for w in range(7):
                    w_mask = active_days & (train_wds == w)
                    if np.any(w_mask):
                        mw = float(np.mean(ea[w_mask]))
                        if mw > 1e-9:
                            ea[w_mask] /= mw
                eta_arith = ea

                # Shock factors relative to robust weekday
                er = np.where(
                    active_days,
                    delta_d / np.maximum(alpha_rob[train_wds], 1e-6),
                    1.0,
                )
                er = np.clip(er, 0.5, 2.0)
                mean_er = float(np.mean(er[active_days]))
                if mean_er > 1e-9:
                    er[active_days] /= mean_er
                eta_rob = er

    return alpha_arith, alpha_rob, eta_arith, eta_rob


def _add_scaled_values_to_pmf(pmf_2d, row_idx, vals, weights, max_tick: int):
    """
    Fast vectorized first-moment-preserving discretization onto 0..max_tick
    using np.bincount.
    """
    R, stride = pmf_2d.shape
    M = max_tick
    total_len = R * stride
    v_clip = np.clip(vals, 0.0, float(M))
    lo = np.floor(v_clip).astype(np.int32)
    hi = np.minimum(lo + 1, M)
    frac = v_clip - lo
    base = row_idx * stride
    pmf_2d += np.bincount(
        base + lo, weights=weights * (1.0 - frac), minlength=total_len
    ).reshape(R, stride)
    pmf_2d += np.bincount(
        base + hi, weights=weights * frac, minlength=total_len
    ).reshape(R, stride)


def _resolve_eta_for_store(wds, days, ranges, eta_day, train_wds):
    k = len(wds)
    T_eta = len(eta_day)
    if T_eta == 0 or k == 0:
        return np.ones(k, dtype=np.float64)
    out = np.ones(k, dtype=np.float64)
    T_w = len(train_wds)
    for j in range(k):
        d = days[j]
        if 0 <= d < T_eta:
            out[j] = float(eta_day[d])
        elif ranges is not None:
            lo_d, hi_d = ranges[j]
            if 0 <= lo_d < hi_d < T_eta and T_w >= T_eta:
                w = int(wds[j])
                acc = 0.0
                cnt = 0
                for cand_d in range(lo_d, hi_d + 1):
                    if int(train_wds[cand_d]) == w:
                        acc += float(eta_day[cand_d])
                        cnt += 1
                if cnt > 0:
                    out[j] = acc / float(cnt)
    return out


def _estimate_store_eb_stats(
    history_list,
    obs_days_list,
    obs_day_ranges_list,
    train_wds: np.ndarray,
    train_rates: np.ndarray,
    target_rates: np.ndarray,
    alpha_base: np.ndarray,
    eta_day: np.ndarray,
    eb_mode: str,
    rho_wd: float,
    kappa_eb: float,
    rho_day: float,
    rho_swknd: float,
    rho_swd_all: float,
    psi_top: float,
    tweedie_p: float,
    beta_instock: float,
):
    """
    Shared core store-level Empirical Bayes statistics:
      - store weekday factors alpha_sw (S, 7) with optional weekend and
        7-weekday EB contrasts
      - generalized Tweedie-p store means mu_raw (S,) with day-shock de-biasing
        and optional top-1 robust shrinkage
      - scale-invariant EB store means mu_eb (S,) (exact bias-corrected log-EB
        or constant-CV linear BLUP) + optional mean-zero relative in-stock shift
      - EB-shrunk store dispersion cv2_s (S,) and posterior mean relative
        variance v_post_s (S,)
      - zero / positive statistics for hurdle & Tweedie models
    """
    S = len(history_list)
    T_eta = len(eta_day)

    alpha_city = 1.0 + rho_wd * (alpha_base - 1.0)
    alpha_city = alpha_city / np.mean(alpha_city)

    n_s = np.zeros(S, dtype=np.float64)
    n_sw = np.zeros((S, 7), dtype=np.float64)
    mu_raw = np.zeros(S, dtype=np.float64)
    mu_shape = np.zeros(S, dtype=np.float64)
    var_lvl = np.zeros(S, dtype=np.float64)
    n_zero = np.zeros(S, dtype=np.float64)
    n_pos = np.zeros(S, dtype=np.float64)
    mu_pos_shape = np.zeros(S, dtype=np.float64)
    cv2_pos_raw = np.zeros(S, dtype=np.float64)

    alpha_sw = np.tile(alpha_city[None, :], (S, 1))
    store_obs = [None] * S

    for si in range(S):
        obs = history_list[si]
        k = len(obs)
        if k == 0:
            continue
        n_s[si] = float(k)
        wds = np.fromiter((w for w, _ in obs), dtype=np.int32, count=k)
        ys = np.fromiter((y for _, y in obs), dtype=np.float64, count=k)
        days = obs_days_list[si]
        ranges = (
            obs_day_ranges_list[si]
            if obs_day_ranges_list is not None
            else None
        )

        for w in wds:
            n_sw[si, w] += 1.0

        # Optional store-specific weekend/weekday contrast
        a_s = alpha_city.copy()
        dy_city = ys / alpha_city[wds]
        if rho_swknd > 0.0:
            is_wknd = wds >= 5
            n_wknd = int(np.sum(is_wknd))
            n_wkdy = k - n_wknd
            if n_wknd >= 2 and n_wkdy >= 4:
                m_wknd = float(np.mean(dy_city[is_wknd]))
                m_wkdy = float(np.mean(dy_city[~is_wknd]))
                if m_wknd > 1e-6 and m_wkdy > 1e-6:
                    d_log = float(np.clip(math.log(m_wknd / m_wkdy), -0.7, 0.7))
                    d_shrunk = rho_swknd * (n_wknd / (n_wknd + 5.0)) * d_log
                    mult = np.empty(7, dtype=np.float64)
                    mult[:5] = math.exp(-2.0 / 7.0 * d_shrunk)
                    mult[5:] = math.exp(5.0 / 7.0 * d_shrunk)
                    a_s = a_s * mult
                    a_s = a_s / np.mean(a_s)

        # Optional store-specific 7-weekday EB contrast
        if rho_swd_all > 0.0 and k >= 6:
            dy_tmp = ys / a_s[wds]
            m_tmp = float(np.mean(dy_tmp))
            if m_tmp > 1e-6:
                d_logs = np.zeros(7, dtype=np.float64)
                for w in range(7):
                    nw = n_sw[si, w]
                    if nw >= 1.0:
                        m_w = float(np.mean(dy_tmp[wds == w]))
                        raw_l = math.log((m_w + 0.15 * m_tmp) / (1.15 * m_tmp))
                        raw_l = float(np.clip(raw_l, -0.6, 0.6))
                        d_logs[w] = rho_swd_all * (nw / (nw + 10.0)) * raw_l
                a_s = a_s * np.exp(d_logs)
                a_s = a_s / np.mean(a_s)

        alpha_sw[si] = a_s
        a_obs = a_s[wds]
        dy_shape = ys / a_obs
        mu_shape[si] = float(np.mean(dy_shape))

        # Day-shock de-biasing ONLY for relative level estimation
        if rho_day > 0.0 and T_eta > 0:
            eta_obs = _resolve_eta_for_store(
                wds, days, ranges, eta_day, train_wds
            )
            g_shock = np.maximum(1.0 + rho_day * (eta_obs - 1.0), 0.35)
        else:
            g_shock = np.ones(k, dtype=np.float64)

        m_factor = a_obs * g_shock
        dy_lvl = ys / m_factor

        # Generalized Tweedie-p weights: w_j = m_j^(2 - p)
        if abs(tweedie_p - 2.0) < 1e-9:
            wt_lvl = np.ones(k, dtype=np.float64)
        else:
            wt_lvl = np.power(np.maximum(m_factor, 0.2), 2.0 - tweedie_p)
        wt_sum = float(np.sum(wt_lvl))

        if psi_top > 0.0 and k >= 5:
            idx_max = int(np.argmax(dy_lvl))
            part = np.partition(dy_lvl, k - 2)
            d_2nd = float(part[k - 2])
            d_max = float(dy_lvl[idx_max])
            dy_adj = dy_lvl.copy()
            dy_adj[idx_max] = (1.0 - psi_top) * d_max + psi_top * d_2nd
            mu_raw[si] = max(0.0, float(np.dot(wt_lvl, dy_adj)) / wt_sum)
        else:
            mu_raw[si] = max(0.0, float(np.dot(wt_lvl, dy_lvl)) / wt_sum)

        if k > 1:
            var_lvl[si] = float(np.var(dy_lvl, ddof=1))

        # Zero / positive statistics for hurdle & Tweedie models
        pos_m = ys > 1e-9
        np_s = int(np.sum(pos_m))
        n_pos[si] = float(np_s)
        n_zero[si] = float(k - np_s)
        if np_s >= 1:
            dy_p = dy_shape[pos_m]
            mp = float(np.mean(dy_p))
            mu_pos_shape[si] = mp
            if np_s >= 2 and mp > 1e-9:
                cv2_pos_raw[si] = float(
                    np.clip(np.var(dy_p, ddof=1) / (mp * mp), 0.03, 6.0)
                )

        store_obs[si] = (wds, ys, dy_shape)

    valid_mask = n_s > 0
    v_post_s = np.zeros(S, dtype=np.float64)

    if np.any(valid_mask):
        # Anchor city-wide mean of mu_raw to observed mean(mu_shape)
        mu_global = max(1e-3, float(np.mean(mu_shape[valid_mask])))
        mean_raw_v = float(np.mean(mu_raw[valid_mask]))
        if mean_raw_v > 1e-9:
            mu_raw[valid_mask] *= mu_global / mean_raw_v

        pos_mask = valid_mask & (mu_raw > 1e-6) & (n_s > 1)
        if np.any(pos_mask):
            cv2_raw_arr = var_lvl[pos_mask] / (mu_raw[pos_mask] ** 2)
            cv2_global = float(np.clip(np.median(cv2_raw_arr), 0.05, 4.0))
        else:
            cv2_global = 0.5

        cv2_s = np.full(S, cv2_global, dtype=np.float64)
        if np.any(pos_mask):
            cv2_raw_clip = np.minimum(
                var_lvl[pos_mask] / (mu_raw[pos_mask] ** 2), 10.0
            )
            nm1 = n_s[pos_mask] - 1.0
            cv2_s[pos_mask] = (nm1 * cv2_raw_clip + 6.0 * cv2_global) / (
                nm1 + 6.0
            )

        v_rel_s = np.where(valid_mask, cv2_s / np.maximum(n_s, 1.0), cv2_global)

        if kappa_eb <= 0.0:
            B_s = np.zeros(S, dtype=np.float64)
            mu_eb = np.where(valid_mask, mu_raw, mu_global)
        elif eb_mode == "log":
            # Exact delta-method & Jensen-unbiased Log-Normal EB
            c_off = max(1.0, 0.05 * mu_global)
            mu_pos_raw = np.maximum(mu_raw, 0.0)
            r_s = mu_pos_raw / (mu_pos_raw + c_off)
            v_log_s = np.log1p((r_s * r_s) * v_rel_s)
            z_s = np.log(mu_pos_raw + c_off) + 0.5 * v_log_s
            m0 = float(np.mean(z_s[valid_mask]))
            tau2_log = max(
                1e-4,
                float(np.var(z_s[valid_mask]))
                - float(np.mean(v_log_s[valid_mask])),
            )
            B_s = (kappa_eb * v_log_s) / (kappa_eb * v_log_s + tau2_log)
            theta_post = (1.0 - B_s) * z_s + B_s * m0
            v_post_log = (1.0 - B_s) * v_log_s
            mu_eb_raw = np.maximum(
                0.0, np.exp(theta_post + 0.5 * v_post_log) - c_off
            )
            mean_eb_raw = float(np.mean(mu_eb_raw[valid_mask]))
            if mean_eb_raw > 1e-9:
                mu_eb_raw = mu_eb_raw * (mu_global / mean_eb_raw)
            mu_eb = np.where(valid_mask, mu_eb_raw, mu_global)
        else:
            # Exact constant-CV linear Empirical Bayes (BLUP)
            cv2_btw = max(
                1e-4,
                float(np.var(mu_raw[valid_mask])) / (mu_global ** 2)
                - float(np.mean(v_rel_s[valid_mask])),
            )
            num_b = kappa_eb * v_rel_s * (1.0 + cv2_btw)
            B_s = num_b / (cv2_btw + num_b)
            mu_eb = np.where(
                valid_mask, (1.0 - B_s) * mu_raw + B_s * mu_global, mu_global
            )

        # Optional mean-zero relative store in-stock shift adjustment
        if (
            abs(beta_instock) > 1e-9
            and train_rates is not None
            and target_rates is not None
        ):
            active_both = valid_mask & (target_rates > 1e-9)
            if int(np.sum(active_both)) >= 10:
                r_tr_m = float(np.mean(train_rates[active_both]))
                r_tg_m = float(np.mean(target_rates[active_both]))
                dr = np.where(
                    active_both,
                    np.clip(
                        (target_rates - r_tg_m) - (train_rates - r_tr_m),
                        -0.35,
                        0.35,
                    ),
                    0.0,
                )
                mult_r = np.exp(beta_instock * dr)
                mu_adj = mu_eb * mult_r
                mean_before = float(np.mean(mu_eb[active_both]))
                mean_after = float(np.mean(mu_adj[active_both]))
                if mean_after > 1e-9:
                    mu_adj[active_both] *= mean_before / mean_after
                mu_eb = mu_adj

        v_post_s = np.where(valid_mask, (1.0 - B_s) * v_rel_s, cv2_global)
    else:
        mu_global = 100.0
        cv2_s = np.full(S, 0.5, dtype=np.float64)
        mu_eb = np.full(S, mu_global, dtype=np.float64)
        v_post_s = np.full(S, 0.1, dtype=np.float64)

    return {
        "n_s": n_s,
        "n_sw": n_sw,
        "mu_shape": mu_shape,
        "mu_eb": mu_eb,
        "mu_global": mu_global,
        "cv2_s": cv2_s,
        "v_post_s": v_post_s,
        "alpha_sw": alpha_sw,
        "n_zero": n_zero,
        "n_pos": n_pos,
        "mu_pos_shape": mu_pos_shape,
        "cv2_pos_raw": cv2_pos_raw,
        "store_obs": store_obs,
    }


def _estimate_peer_hurdle_params(st: dict, m_disp: float = 12.0):
    """
    Shared volume-matched peer Beta-Binomial EB zero probability (with
    Poisson-Tweedie weekday scaling) and peer EB positive CV^2.
    """
    n_s = st["n_s"]
    mu_eb = st["mu_eb"]
    alpha_sw = st["alpha_sw"]
    n_zero = st["n_zero"]
    n_pos = st["n_pos"]
    cv2_pos_raw = st["cv2_pos_raw"]
    S = len(n_s)

    order_mu = np.argsort(mu_eb)
    ranks_mu = np.empty(S, dtype=np.float64)
    ranks_mu[order_mu] = np.arange(S, dtype=np.float64)
    diff_mu = ranks_mu[:, None] - ranks_mu[None, :]
    K_mu = np.exp(-0.5 * (diff_mu / 35.0) ** 2)
    np.fill_diagonal(K_mu, 0.0)

    n_tot_peer = K_mu @ n_s
    n_z_peer = K_mu @ n_zero
    global_p0 = float(np.sum(n_zero)) / max(float(np.sum(n_s)), 1.0)
    p0_prior = np.where(
        n_tot_peer > 1e-6, n_z_peer / np.maximum(n_tot_peer, 1e-6), global_p0
    )
    m0 = 12.0
    p0_s = (n_zero + m0 * p0_prior) / (n_s + m0)
    p0_s = np.clip(p0_s, 0.0, 0.95)

    has_cvp = n_pos >= 2.0
    wt_cvp = np.where(has_cvp, n_pos - 1.0, 0.0)
    if np.any(has_cvp):
        global_cvp = float(np.clip(np.median(cv2_pos_raw[has_cvp]), 0.08, 3.0))
    else:
        global_cvp = 0.45
    denom_cvp = K_mu @ wt_cvp
    num_cvp = K_mu @ (wt_cvp * cv2_pos_raw)
    cvp_prior = np.where(
        denom_cvp > 1e-6, num_cvp / np.maximum(denom_cvp, 1e-6), global_cvp
    )
    cv2_pos_eb = np.where(
        has_cvp,
        (wt_cvp * cv2_pos_raw + m_disp * cvp_prior) / (wt_cvp + m_disp),
        cvp_prior,
    )
    cv2_pos_eb = np.clip(cv2_pos_eb, 0.04, 5.0)

    # Poisson-Tweedie weekday zero probability: p0_{s,w} = p0_s ** alpha_{s,w}
    p0_sw = np.where(
        p0_s[:, None] > 1e-6,
        np.power(np.maximum(p0_s[:, None], 1e-9), alpha_sw),
        0.0,
    )
    p0_sw = np.clip(p0_sw, 0.0, 0.98)

    return p0_s, p0_sw, cv2_pos_eb


def compute_component_cdfs(
    history_list,
    obs_days_list,
    obs_day_ranges_list,
    train_wds: np.ndarray,
    train_rates: np.ndarray,
    target_rates: np.ndarray,
    max_tick: int,
    alpha_base: np.ndarray,
    eta_day: np.ndarray,
    eb_mode: str,
    rho_wd: float,
    kappa_eb: float,
    rho_day: float,
    rank_sigma: float,
    cv_sigma: float,
    rho_swknd: float,
    rho_swd_all: float,
    beta_wd_peer: float,
    psi_top: float,
    tweedie_p: float,
    beta_instock: float,
    hurdle_peer: bool,
):
    """
    Build the 3 nonparametric component CDFs (shape (S, 7, M+1), float32),
    observation counts, and posterior mean relative variance v_post_s:
      - F1: store's own same-weekday observations (EB mean-scaled)
      - F2: store's all observations (weekday-adjusted & EB mean-scaled)
      - F3: mean-unbiased 2D (volume + dispersion) peer-store EB ratio CDF
            (either standard pooled ratio or hurdle zero-separated peer-EB)
    """
    S = len(history_list)
    M = max_tick

    st = _estimate_store_eb_stats(
        history_list,
        obs_days_list,
        obs_day_ranges_list,
        train_wds=train_wds,
        train_rates=train_rates,
        target_rates=target_rates,
        alpha_base=alpha_base,
        eta_day=eta_day,
        eb_mode=eb_mode,
        rho_wd=rho_wd,
        kappa_eb=kappa_eb,
        rho_day=rho_day,
        rho_swknd=rho_swknd,
        rho_swd_all=rho_swd_all,
        psi_top=psi_top,
        tweedie_p=tweedie_p,
        beta_instock=beta_instock,
    )
    n_s = st["n_s"]
    n_sw = st["n_sw"]
    mu_shape = st["mu_shape"]
    mu_eb = st["mu_eb"]
    cv2_s = st["cv2_s"]
    v_post_s = st["v_post_s"]
    alpha_sw = st["alpha_sw"]
    n_pos = st["n_pos"]
    mu_pos_shape = st["mu_pos_shape"]
    store_obs = st["store_obs"]

    mean_scale = np.where(
        mu_shape > 1e-9, mu_eb / np.maximum(mu_shape, 1e-9), 1.0
    )

    P1 = np.zeros((S * 7, M + 1), dtype=np.float64)
    P2 = np.zeros((S * 7, M + 1), dtype=np.float64)

    c1_rows = []
    c1_vals = []
    c1_wts = []
    c2_rows = []
    c2_vals = []
    c2_wts = []

    H_all = np.zeros((S, N_RATIO_BINS), dtype=np.float64)
    H_wd = np.zeros((S, 7, N_RATIO_BINS), dtype=np.float64)
    has_ratio = np.zeros(S, dtype=np.bool_)

    for si in range(S):
        if store_obs[si] is None:
            continue
        wds, ys, dy = store_obs[si]
        k = len(ys)
        ms = mean_scale[si]
        a_s = alpha_sw[si]

        # Component 1: same-weekday observations
        for j in range(k):
            w = int(wds[j])
            c1_rows.append(si * 7 + w)
            c1_vals.append(ys[j] * ms)
            c1_wts.append(1.0 / n_sw[si, w])

        # Component 2: all-days weekday-adjusted observations
        dy_scaled = dy * ms
        inv_k = 1.0 / float(k)
        for w_tgt in range(7):
            row = si * 7 + w_tgt
            c2_rows.append(np.full(k, row, dtype=np.int32))
            c2_vals.append(dy_scaled * a_s[w_tgt])
            c2_wts.append(np.full(k, inv_k, dtype=np.float64))

        # Ratio histogram for Component 3
        if hurdle_peer:
            pos_m = ys > 1e-9
            kp = int(np.sum(pos_m))
            if kp >= 1 and mu_pos_shape[si] > 1e-9:
                has_ratio[si] = True
                dy_p = dy[pos_m]
                wds_p = wds[pos_m]
                if kp >= 2:
                    a_wt = math.sqrt(kp * (kp - 1.0)) - (kp - 1.0)
                    total_dp = float(np.sum(dy_p))
                    denoms = (total_dp + (a_wt - 1.0) * dy_p) / (a_wt + kp - 1.0)
                    denoms = np.where(denoms > 1e-9, denoms, mu_pos_shape[si])
                else:
                    denoms = np.full(kp, mu_pos_shape[si], dtype=np.float64)
                ratios = dy_p / denoms
                bins = np.clip(
                    np.searchsorted(RATIO_EDGES, ratios, side="right"),
                    1,
                    N_RATIO_BINS - 1,
                )
                for j in range(kp):
                    b = int(bins[j])
                    w = int(wds_p[j])
                    H_all[si, b] += 1.0
                    H_wd[si, w, b] += 1.0
                H_all[si] /= float(kp)
        else:
            if mu_shape[si] > 1e-9:
                has_ratio[si] = True
                if k >= 2:
                    a_wt = math.sqrt(k * (k - 1.0)) - (k - 1.0)
                    total_dy = float(np.sum(dy))
                    denoms = (total_dy + (a_wt - 1.0) * dy) / (a_wt + k - 1.0)
                    denoms = np.where(denoms > 1e-9, denoms, mu_shape[si])
                else:
                    denoms = np.full(k, mu_shape[si], dtype=np.float64)
                ratios = dy / denoms
                bins = np.where(
                    ratios <= 1e-12,
                    0,
                    np.clip(
                        np.searchsorted(RATIO_EDGES, ratios, side="right"),
                        1,
                        N_RATIO_BINS - 1,
                    ),
                )
                for j in range(k):
                    b = int(bins[j])
                    w = int(wds[j])
                    H_all[si, b] += 1.0
                    H_wd[si, w, b] += 1.0
                H_all[si] /= float(k)

    if c1_rows:
        _add_scaled_values_to_pmf(
            P1,
            np.asarray(c1_rows, dtype=np.int32),
            np.asarray(c1_vals, dtype=np.float64),
            np.asarray(c1_wts, dtype=np.float64),
            M,
        )
    if c2_rows:
        _add_scaled_values_to_pmf(
            P2,
            np.concatenate(c2_rows),
            np.concatenate(c2_vals),
            np.concatenate(c2_wts),
            M,
        )

    # Component 3: Mean-Unbiased 2D Peer-Store Empirical Bayes Distribution
    P3 = np.zeros((S * 7, M + 1), dtype=np.float64)
    if np.any(has_ratio):
        if hurdle_peer:
            _p0_s, p0_sw, cv2_pos_eb = _estimate_peer_hurdle_params(st, 12.0)
            disp_metric = cv2_pos_eb
            cnt_wt = n_pos
        else:
            p0_sw = None
            disp_metric = cv2_s
            cnt_wt = n_s

        order_mu = np.argsort(mu_eb)
        ranks_mu = np.empty(S, dtype=np.float64)
        ranks_mu[order_mu] = np.arange(S, dtype=np.float64)

        if rank_sigma >= 500.0:
            K_mat = np.ones((S, S), dtype=np.float64)
        else:
            diff_mu = ranks_mu[:, None] - ranks_mu[None, :]
            K_mat = np.exp(-0.5 * (diff_mu / rank_sigma) ** 2)

        if cv_sigma < 500.0:
            order_cv = np.argsort(disp_metric)
            ranks_cv = np.empty(S, dtype=np.float64)
            ranks_cv[order_cv] = np.arange(S, dtype=np.float64)
            diff_cv = ranks_cv[:, None] - ranks_cv[None, :]
            K_mat *= np.exp(-0.5 * (diff_cv / cv_sigma) ** 2)

        np.fill_diagonal(K_mat, 0.0)
        K_mat *= np.where(has_ratio, cnt_wt, 0.0)[None, :]

        row_sums = K_mat.sum(axis=1, keepdims=True)
        zero_rows = row_sums[:, 0] <= 1e-12
        if np.any(zero_rows):
            K_mat[zero_rows] = np.where(has_ratio, cnt_wt, 0.0)[None, :]
            row_sums = K_mat.sum(axis=1, keepdims=True)
        K_norm = K_mat / np.maximum(row_sums, 1e-12)

        H_peer_all = K_norm @ H_all
        H_peer_all /= np.maximum(H_peer_all.sum(axis=1, keepdims=True), 1e-12)

        H_peer_sw = np.empty((S, 7, N_RATIO_BINS), dtype=np.float64)
        if beta_wd_peer > 0.0:
            for w in range(7):
                hw = K_mat @ H_wd[:, w, :]
                hw_sum = hw.sum(axis=1, keepdims=True)
                hw_norm = np.where(
                    hw_sum > 1e-12, hw / np.maximum(hw_sum, 1e-12), H_peer_all
                )
                H_peer_sw[:, w, :] = (
                    (1.0 - beta_wd_peer) * H_peer_all + beta_wd_peer * hw_norm
                )
        else:
            H_peer_sw[:, :, :] = H_peer_all[:, None, :]

        peer_mean_sw = np.einsum("swb,b->sw", H_peer_sw, RATIO_CENTERS)

        if hurdle_peer:
            p0_flat = p0_sw.reshape(S * 7)
            mu_pos_sw = (mu_eb[:, None] * alpha_sw) / np.maximum(
                1.0 - p0_sw, 1e-4
            )
            scales_sw = (
                mu_pos_sw / np.maximum(peer_mean_sw, 1e-6)
            ).reshape(S * 7)
            vals_3 = scales_sw[:, None] * RATIO_CENTERS[None, 1:]
            wts_3 = (
                (1.0 - p0_flat)[:, None]
                * H_peer_sw[:, :, 1:].reshape(S * 7, N_RATIO_BINS - 1)
            )
            rows_3 = np.repeat(
                np.arange(S * 7, dtype=np.int32), N_RATIO_BINS - 1
            )
            P3[:, 0] += p0_flat
            _add_scaled_values_to_pmf(
                P3, rows_3, vals_3.ravel(), wts_3.ravel(), M
            )
        else:
            scales_sw = (
                mu_eb[:, None] * alpha_sw / np.maximum(peer_mean_sw, 1e-6)
            ).reshape(S * 7)
            vals_3 = scales_sw[:, None] * RATIO_CENTERS[None, :]
            wts_3 = H_peer_sw.reshape(S * 7, N_RATIO_BINS)
            rows_3 = np.repeat(np.arange(S * 7, dtype=np.int32), N_RATIO_BINS)
            _add_scaled_values_to_pmf(
                P3, rows_3, vals_3.ravel(), wts_3.ravel(), M
            )
    else:
        P3[:, 0] = 1.0

    F1 = np.clip(np.cumsum(P1, axis=1), 0.0, 1.0).reshape(S, 7, M + 1).astype(
        np.float32
    )
    F2 = np.clip(np.cumsum(P2, axis=1), 0.0, 1.0).reshape(S, 7, M + 1).astype(
        np.float32
    )
    F3 = np.clip(np.cumsum(P3, axis=1), 0.0, 1.0).reshape(S, 7, M + 1).astype(
        np.float32
    )
    F1[:, :, -1] = 1.0
    F2[:, :, -1] = 1.0
    F3[:, :, -1] = 1.0

    return (
        F1,
        F2,
        F3,
        n_sw.astype(np.float32),
        n_s.astype(np.float32),
        v_post_s.astype(np.float64),
    )


def compute_parametric_hurdle_cdf(
    history_list,
    obs_days_list,
    obs_day_ranges_list,
    train_wds: np.ndarray,
    train_rates: np.ndarray,
    target_rates: np.ndarray,
    max_tick: int,
    alpha_base: np.ndarray,
    eta_day: np.ndarray,
    family: str,
    eb_mode: str,
    rho_wd: float,
    kappa_eb: float,
    rho_day: float,
    rho_swknd: float,
    rho_swd_all: float,
    psi_top: float,
    tweedie_p: float,
    beta_instock: float,
    m_disp: float,
    p_disp: float,
    gamma_post: float,
    sigma_drift: float,
):
    """
    Smooth parametric Empirical Bayes CDF (shape (S, 7, M+1), float32):
      - family == "gamma": Hurdle-Gamma with Tweedie weekday dispersion scaling
      - family == "lognormal": Hurdle-LogNormal with Tweedie weekday dispersion scaling
      - family == "tweedie": Exact Compound Poisson-Gamma (Tweedie) mixture
    All preserve exact unconditional mean mu_{s,w} = mu_eb[s] * alpha_{s,w}.
    """
    S = len(history_list)
    M = max_tick
    st = _estimate_store_eb_stats(
        history_list,
        obs_days_list,
        obs_day_ranges_list,
        train_wds=train_wds,
        train_rates=train_rates,
        target_rates=target_rates,
        alpha_base=alpha_base,
        eta_day=eta_day,
        eb_mode=eb_mode,
        rho_wd=rho_wd,
        kappa_eb=kappa_eb,
        rho_day=rho_day,
        rho_swknd=rho_swknd,
        rho_swd_all=rho_swd_all,
        psi_top=psi_top,
        tweedie_p=tweedie_p,
        beta_instock=beta_instock,
    )

    mu_eb = st["mu_eb"]
    v_post_s = st["v_post_s"]
    alpha_sw = st["alpha_sw"]
    cv2_s = st["cv2_s"]

    _p0_s, p0_sw, cv2_pos_eb = _estimate_peer_hurdle_params(st, m_disp=m_disp)

    # Weekday-scaled positive dispersion (Tweedie variance-mean power law)
    if abs(p_disp - 2.0) > 1e-9:
        f_disp = np.power(np.maximum(alpha_sw, 0.2), p_disp - 2.0)
        f_disp /= np.maximum(np.mean(f_disp, axis=1, keepdims=True), 1e-9)
        cv2_pos_sw = np.clip(cv2_pos_eb[:, None] * f_disp, 0.04, 5.0)
    else:
        cv2_pos_sw = np.broadcast_to(cv2_pos_eb[:, None], (S, 7)).copy()

    mu_sw = np.maximum(0.0, mu_eb[:, None] * alpha_sw)  # (S, 7)
    mu_pos_sw = mu_sw / np.maximum(1.0 - p0_sw, 1e-4)  # (S, 7)

    u_grid = np.arange(M + 1, dtype=np.float64) + 0.5  # (M+1,)
    Q = np.ones((S, 7, M + 1), dtype=np.float64)
    active = mu_pos_sw > 1e-6

    if family == "tweedie" and HAS_SCIPY_SPECIAL:
        # Start with exact mean/variance-matched Hurdle-Gamma baseline
        k_sw = np.clip(1.0 / cv2_pos_sw, 0.25, 40.0)
        scale_sw = np.where(active, mu_pos_sw / k_sw, 1.0)
        z_arg = u_grid[None, None, :] / np.maximum(scale_sw[:, :, None], 1e-9)
        F_pos = scipy_gammainc(k_sw[:, :, None], z_arg)
        Q = np.where(
            active[:, :, None],
            p0_sw[:, :, None] + (1.0 - p0_sw[:, :, None]) * F_pos,
            1.0,
        )

        # Compute exact Compound Poisson-Gamma for store-weekdays with
        # non-trivial zero probability and valid Compound Poisson dispersion
        # Unconditional CV^2 from hurdle components:
        # Var(Y) = (1-p0)*(Var(Y+) + p0*mu+^2) => CV^2_tot = (cv2_pos + p0)/(1-p0)
        cv2_tot_sw = (cv2_pos_sw + p0_sw) / np.maximum(1.0 - p0_sw, 1e-4)
        lam_sw = np.where(
            p0_sw > 1e-6, -np.log(np.clip(p0_sw, 1e-6, 0.98)), 25.0
        )
        cp_mask = (
            active
            & (p0_sw > 0.004)
            & (lam_sw <= 14.0)
            & (lam_sw * cv2_tot_sw > 1.06)
        )
        if np.any(cp_mask):
            idx_s, idx_w = np.where(cp_mask)
            lam_k = lam_sw[idx_s, idx_w]
            mu_k = mu_sw[idx_s, idx_w]
            cv2_k = cv2_tot_sw[idx_s, idx_w]
            a_k = np.clip(1.0 / (lam_k * cv2_k - 1.0), 0.25, 25.0)
            theta_k = np.maximum(mu_k / (lam_k * a_k), 1e-6)
            log_lam_k = np.log(lam_k)

            K_cp = len(idx_s)
            F_cp = np.repeat(np.exp(-lam_k)[:, None], M + 1, axis=1)
            max_m = min(
                52, int(math.ceil(float(np.max(lam_k)) + 6.0 * math.sqrt(float(np.max(lam_k))) + 6.0))
            )
            for m in range(1, max_m + 1):
                w_m = np.exp(-lam_k + m * log_lam_k - math.lgamma(m + 1))
                sub = w_m > 1e-6
                if not np.any(sub):
                    continue
                z_sub = u_grid[None, :] / theta_k[sub, None]
                F_cp[sub] += w_m[sub, None] * scipy_gammainc(
                    m * a_k[sub, None], z_sub
                )
            Q[idx_s, idx_w, :] = F_cp

    elif family == "gamma" and HAS_SCIPY_SPECIAL:
        k_sw = np.clip(1.0 / cv2_pos_sw, 0.25, 40.0)
        scale_sw = np.where(active, mu_pos_sw / k_sw, 1.0)
        z_arg = u_grid[None, None, :] / np.maximum(scale_sw[:, :, None], 1e-9)
        F_pos = scipy_gammainc(k_sw[:, :, None], z_arg)
        Q = np.where(
            active[:, :, None],
            p0_sw[:, :, None] + (1.0 - p0_sw[:, :, None]) * F_pos,
            1.0,
        )
    elif HAS_SCIPY_SPECIAL:
        # Hurdle-LogNormal
        sig2_sw = np.log1p(cv2_pos_sw)
        sig_sw = np.sqrt(sig2_sw)
        mu_log_sw = np.where(
            active,
            np.log(np.maximum(mu_pos_sw, 1e-9)) - 0.5 * sig2_sw,
            0.0,
        )
        log_u = np.log(u_grid)
        inv_s2 = 1.0 / (math.sqrt(2.0) * sig_sw[:, :, None])
        z_arg = (log_u[None, None, :] - mu_log_sw[:, :, None]) * inv_s2
        F_pos = 0.5 * scipy_erfc(-z_arg)
        Q = np.where(
            active[:, :, None],
            p0_sw[:, :, None] + (1.0 - p0_sw[:, :, None]) * F_pos,
            1.0,
        )
    else:
        # Pure-NumPy fallback if scipy.special is unavailable
        sig2_sw = np.log1p(cv2_pos_sw)
        sig_sw = np.sqrt(sig2_sw)
        mu_log_sw = np.where(
            active,
            np.log(np.maximum(mu_pos_sw, 1e-9)) - 0.5 * sig2_sw,
            0.0,
        )
        log_u = np.log(u_grid)
        inv_s2 = 1.0 / (math.sqrt(2.0) * sig_sw)
        erfc_vec = np.vectorize(math.erfc, otypes=[np.float64])
        for si in range(S):
            for w in range(7):
                if active[si, w]:
                    z = (log_u - mu_log_sw[si, w]) * inv_s2[si, w]
                    fp = 0.5 * erfc_vec(-z)
                    Q[si, w] = p0_sw[si, w] + (1.0 - p0_sw[si, w]) * fp

    Q = np.clip(Q, 0.0, 1.0)
    Q = np.maximum.accumulate(Q, axis=2)
    Q[:, :, -1] = 1.0
    Q_f32 = Q.astype(np.float32)
    return apply_predictive_uncertainty(Q_f32, v_post_s, gamma_post, sigma_drift)


def apply_predictive_uncertainty(
    Q: np.ndarray,
    v_post_s: np.ndarray,
    gamma_post: float,
    sigma_drift: float,
):
    """
    Convolve Q (S, 7, M+1) with a mean-preserving 5-point Gauss-Hermite
    multiplicative log-normal kernel of std sqrt(gamma_post*v_post_s + sigma_drift^2).
    """
    if gamma_post <= 1e-9 and sigma_drift <= 1e-9:
        return Q

    S, W, Mp1 = Q.shape
    M = Mp1 - 1
    sig_sq = np.maximum(0.0, gamma_post * v_post_s + sigma_drift * sigma_drift)
    sig = np.minimum(np.sqrt(sig_sq), 0.75)
    if float(np.max(sig)) <= 1e-5:
        return Q

    log_m = sig[:, None] * GH_Z[None, :] - 0.5 * (sig[:, None] ** 2)
    m_nodes = np.exp(log_m)
    m_mean = m_nodes @ GH_W
    m_nodes /= np.maximum(m_mean[:, None], 1e-9)

    x_grid = np.arange(Mp1, dtype=np.float64)
    Q_out = np.zeros_like(Q, dtype=np.float32)
    s_idx = np.arange(S, dtype=np.int32)[:, None, None]
    w_idx = np.arange(W, dtype=np.int32)[None, :, None]

    for q_idx in range(5):
        wt_q = np.float32(GH_W[q_idx])
        u = np.clip(
            x_grid[None, :] / m_nodes[:, q_idx : q_idx + 1], 0.0, float(M)
        )
        lo = np.floor(u).astype(np.int32)
        hi = np.minimum(lo + 1, M)
        frac = (u - lo).astype(np.float32)[:, None, :]
        q_lo = Q[s_idx, w_idx, lo[:, None, :]]
        q_hi = Q[s_idx, w_idx, hi[:, None, :]]
        Q_out += wt_q * ((1.0 - frac) * q_lo + frac * q_hi)

    Q_out = np.clip(Q_out, np.float32(0.0), np.float32(1.0))
    Q_out = np.maximum.accumulate(Q_out, axis=2)
    Q_out[:, :, -1] = 1.0
    return Q_out


def apply_global_spread_2d(P_cdf: np.ndarray, sigma_ens: float):
    """
    Mean-preserving 5-point Gauss-Hermite multiplicative convolution on a
    2D CDF matrix P_cdf (K, M+1) for post-ensemble spread calibration.
    """
    if sigma_ens <= 1e-6 or P_cdf.shape[0] == 0:
        return P_cdf
    sig = min(float(sigma_ens), 0.50)
    log_m = sig * GH_Z - 0.5 * (sig * sig)
    m_nodes = np.exp(log_m)
    m_nodes /= float(np.dot(m_nodes, GH_W))

    Mp1 = P_cdf.shape[1]
    M = Mp1 - 1
    x_grid = np.arange(Mp1, dtype=np.float64)
    P_out = np.zeros_like(P_cdf, dtype=np.float32)
    for q_idx in range(5):
        wt_q = np.float32(GH_W[q_idx])
        u = np.clip(x_grid / m_nodes[q_idx], 0.0, float(M))
        lo = np.floor(u).astype(np.int32)
        hi = np.minimum(lo + 1, M)
        frac = (u - lo).astype(np.float32)[None, :]
        P_out += wt_q * ((1.0 - frac) * P_cdf[:, lo] + frac * P_cdf[:, hi])
    P_out = np.clip(P_out, np.float32(0.0), np.float32(1.0))
    P_out = np.maximum.accumulate(P_out, axis=1)
    P_out[:, -1] = 1.0
    return P_out


def mix_and_convolve_cdfs(
    F1,
    F2,
    F3,
    n_sw,
    n_s,
    v_post_s,
    w1: float,
    M3: float,
    gamma_post: float,
    sigma_drift: float,
):
    wt1 = (w1 * n_sw)[:, :, None]
    wt2 = n_s[:, None, None]
    wt3 = np.float32(M3)
    denom = wt1 + wt2 + wt3
    zero_mask = denom <= 1e-12
    if np.any(zero_mask):
        wt3_arr = np.where(zero_mask, np.float32(1.0), wt3)
        denom = wt1 + wt2 + wt3_arr
        Q = (wt1 * F1 + wt2 * F2 + wt3_arr * F3) / denom
    else:
        Q = (wt1 * F1 + wt2 * F2 + wt3 * F3) / denom
    Q = np.clip(Q, np.float32(0.0), np.float32(1.0))
    Q[:, :, -1] = 1.0
    return apply_predictive_uncertainty(Q, v_post_s, gamma_post, sigma_drift)


def build_raw_empirical_cdfs(history_list, max_tick: int):
    """
    Reference 3:1 same-weekday vs other-weekday raw empirical CDF Q_{s,w}
    directly on each store's public observations (global fallback if empty).
    """
    S = len(history_list)
    M = max_tick
    Q = np.zeros((S, 7, M + 1), dtype=np.float32)

    all_pmf = np.zeros(M + 1, dtype=np.float64)
    all_cnt = 0.0
    for obs in history_list:
        for _w, ov in obs:
            v_i = int(round(min(max(ov, 0.0), float(M))))
            all_pmf[v_i] += 1.0
            all_cnt += 1.0
    if all_cnt > 0.0:
        all_cdf = np.cumsum(all_pmf / all_cnt).astype(np.float32)
        all_cdf[-1] = 1.0
    else:
        all_cdf = np.ones(M + 1, dtype=np.float32)

    for si, obs in enumerate(history_list):
        if not obs:
            Q[si, :, :] = all_cdf[None, :]
            continue
        pmf_all = np.zeros(M + 1, dtype=np.float64)
        pmf_wd = np.zeros((7, M + 1), dtype=np.float64)
        for ow, ov in obs:
            v_i = int(round(min(max(ov, 0.0), float(M))))
            pmf_all[v_i] += 1.0
            pmf_wd[ow, v_i] += 1.0
        n_tot = float(len(obs))
        for tw in range(7):
            p = pmf_all + 2.0 * pmf_wd[tw]
            p /= max(n_tot + 2.0 * float(np.sum(pmf_wd[tw])), 1e-12)
            Q[si, tw] = np.clip(np.cumsum(p), 0.0, 1.0).astype(np.float32)
            Q[si, tw, -1] = 1.0
    return Q


# =============================================================================
# Store-Schedule-Weighted Temporal CV & Multi-Family Out-of-Fold Ensembling
# =============================================================================


def build_cv_folds(prob: dict):
    history = prob["history"]
    obs_days = prob["obs_days"]
    obs_day_ranges = prob["obs_day_ranges"]
    obs_folds = prob["obs_folds"]
    train_wds = prob["train_wds"]
    fold_day_counts = prob["fold_day_counts"]
    n_train_days = max(1, prob["n_train_days"])
    sched_store_counts = prob["sched_store_counts"]
    S = prob["S"]
    M = prob["max_tick"]
    short_cost = prob["short_cost"]
    over_cost = prob["over_cost"]
    n_folds = prob["n_folds"]

    x_grid = np.arange(M + 1, dtype=np.float64)
    cv_data = []

    for f in range(n_folds):
        train_hist = [[] for _ in range(S)]
        train_days = [[] for _ in range(S)]
        train_ranges = [[] for _ in range(S)]
        val_obs_per_store = [[] for _ in range(S)]

        for si in range(S):
            for (wd, val), d, rng, fid in zip(
                history[si], obs_days[si], obs_day_ranges[si], obs_folds[si]
            ):
                if fid == f:
                    val_obs_per_store[si].append((wd, val))
                else:
                    train_hist[si].append((wd, val))
                    train_days[si].append(d)
                    train_ranges[si].append(rng)

        f_days = max(1, fold_day_counts[f])
        tr_days = max(1, n_train_days - f_days)
        tr_rates = np.array(
            [len(train_hist[si]) / float(tr_days) for si in range(S)],
            dtype=np.float64,
        )
        tg_rates = np.array(
            [len(val_obs_per_store[si]) / float(f_days) for si in range(S)],
            dtype=np.float64,
        )

        eval_si = []
        eval_wd = []
        eval_pi = []
        eval_w_item = []
        val_cost_rows = []

        for si in range(S):
            vobs = val_obs_per_store[si]
            if not vobs:
                continue
            sc_wt = float(sched_store_counts[si])
            if sc_wt <= 0.0:
                sc_wt = 1.0
            v_wds = np.array([w for w, _ in vobs], dtype=np.int32)
            v_vals = np.array([v for _, v in vobs], dtype=np.float64)
            present_wds = sorted(set(int(w) for w in v_wds))
            per_wd_wt = sc_wt / float(len(present_wds))

            diff_mat = v_vals[:, None] - x_grid[None, :]
            loss_mat = np.where(
                diff_mat > 0.0, short_cost * diff_mat, over_cost * (-diff_mat)
            )

            for w in present_wds:
                wt = np.where(v_wds == w, 3.0, 1.0)
                wt = wt / wt.sum()
                pi_w = np.bincount(v_wds, weights=wt, minlength=7)
                eval_si.append(si)
                eval_wd.append(w)
                eval_pi.append(pi_w)
                eval_w_item.append(per_wd_wt)
                val_cost_rows.append((wt @ loss_mat).astype(np.float32))

        eval_w_arr = np.asarray(eval_w_item, dtype=np.float64)
        w_sum = float(np.sum(eval_w_arr))
        eval_w_norm = eval_w_arr / w_sum if w_sum > 0.0 else eval_w_arr

        val_cost_table = (
            np.vstack(val_cost_rows)
            if val_cost_rows
            else np.zeros((0, M + 1), dtype=np.float32)
        )

        alpha_arith, alpha_rob, eta_arith, eta_rob = fit_weekday_and_day_factors(
            train_hist, train_days, train_wds
        )
        raw_cdf = build_raw_empirical_cdfs(train_hist, M)

        cv_data.append(
            {
                "train_hist": train_hist,
                "train_days": train_days,
                "train_ranges": train_ranges,
                "train_rates": tr_rates,
                "target_rates": tg_rates,
                "alpha_arith": alpha_arith,
                "alpha_rob": alpha_rob,
                "eta_arith": eta_arith,
                "eta_rob": eta_rob,
                "raw_cdf": raw_cdf,
                "eval_si": np.asarray(eval_si, dtype=np.int32),
                "eval_wd": np.asarray(eval_wd, dtype=np.int32),
                "eval_pi": np.asarray(eval_pi, dtype=np.float32),
                "eval_w_norm": eval_w_norm,
                "eval_w_total": w_sum,
                "val_cost_table": val_cost_table,
                "ar_K": np.arange(len(eval_si), dtype=np.int32),
            }
        )
    return cv_data


def _quantiles_from_cdf(cdf_2d: np.ndarray, tau: float, max_tick: int):
    q = np.sum(cdf_2d < tau, axis=1, dtype=np.int32)
    return np.minimum(q, max_tick)


def score_fold_pcdfs_on_cv(
    fold_pcdfs,
    cv_data,
    short_cost: float,
    over_cost: float,
    max_tick: int,
    target_caps,
    regime_weights: np.ndarray,
):
    """
    Fast CV scoring from per-fold item CDFs P_cdf (K, M+1) across multiple
    capacity regimes, with exact fractional tie-breaking interpolation at the
    dual threshold to eliminate discrete-step bias.
    """
    tau0 = short_cost / (short_cost + over_cost)
    n_regimes = len(target_caps)
    regime_totals = np.zeros(n_regimes, dtype=np.float64)
    total_wt = 0.0

    for f_idx, fd in enumerate(cv_data):
        K = len(fd["eval_si"])
        if K == 0:
            continue
        w_fold = fd["eval_w_total"]
        w_norm = fd["eval_w_norm"]
        cost_tbl = fd["val_cost_table"]
        ar_K = fd["ar_K"]
        total_wt += w_fold

        P_cdf = fold_pcdfs[f_idx]
        x_unc = _quantiles_from_cdf(P_cdf, tau0, max_tick)
        mean_unc = float(np.dot(w_norm, x_unc))
        max_x_unc = min(max_tick, int(np.max(x_unc)) + 1)
        P_slice = P_cdf[:, : max_x_unc + 1]

        loss_unc = None
        for r_idx, cap_avg in enumerate(target_caps):
            if cap_avg is None or mean_unc <= cap_avg:
                if loss_unc is None:
                    loss_unc = float(np.dot(w_norm, cost_tbl[ar_K, x_unc]))
                regime_totals[r_idx] += loss_unc * w_fold
            else:
                lo, hi = 0.0, tau0
                x_lo = np.zeros(K, dtype=np.int32)
                m_lo = 0.0
                x_hi = x_unc
                m_hi = mean_unc
                for _ in range(16):
                    mid = 0.5 * (lo + hi)
                    xm = _quantiles_from_cdf(P_slice, mid, max_x_unc)
                    mm = float(np.dot(w_norm, xm))
                    if mm <= cap_avg:
                        lo = mid
                        x_lo = xm
                        m_lo = mm
                    else:
                        hi = mid
                        x_hi = xm
                        m_hi = mm
                loss_lo = float(np.dot(w_norm, cost_tbl[ar_K, x_lo]))
                if m_hi > m_lo + 1e-9 and cap_avg > m_lo + 1e-9:
                    alpha = min(
                        1.0, max(0.0, (cap_avg - m_lo) / (m_hi - m_lo))
                    )
                    loss_hi = float(np.dot(w_norm, cost_tbl[ar_K, x_hi]))
                    loss_r = (1.0 - alpha) * loss_lo + alpha * loss_hi
                else:
                    loss_r = loss_lo
                regime_totals[r_idx] += loss_r * w_fold

    regime_avgs = regime_totals / max(total_wt, 1e-12)
    return float(np.dot(regime_weights, regime_avgs)), regime_avgs


def _mix_q_to_pcdfs(fold_q_cdfs, cv_data):
    out = []
    for f_idx, fd in enumerate(cv_data):
        Q = fold_q_cdfs[f_idx]
        if len(fd["eval_si"]) == 0:
            out.append(np.zeros((0, Q.shape[2]), dtype=np.float32))
        else:
            out.append(
                np.einsum(
                    "kw,kwx->kx", fd["eval_pi"], Q[fd["eval_si"]], optimize=True
                )
            )
    return out


def select_best_models(prob: dict, cv_budget_sec: float):
    """
    Hyperparameter search for nonparametric 2D peer-pooled EB (standard and
    hurdle peer-EB), tuning of parametric Hurdle-Gamma, Hurdle-LogNormal, and
    Exact Compound Poisson-Gamma (Tweedie) EB models, out-of-fold simplex
    ensembling, and post-ensemble spread calibration.

    Nonparametric parameter tuple (18 items):
      0: eb_mode ("log" | "linear")
      1: wd_mode ("arith" | "robust")
      2: rho_wd
      3: kappa_eb
      4: rho_day
      5: rank_sigma
      6: cv_sigma
      7: rho_swknd
      8: rho_swd_all
      9: beta_wd_peer
     10: psi_top
     11: tweedie_p
     12: beta_instock
     13: hurdle_peer (bool)
     14: w1
     15: M3
     16: gamma_post
     17: sigma_drift
    """
    t0 = time.monotonic()
    cv_data = build_cv_folds(prob)
    train_wds = prob["train_wds"]
    short_cost = prob["short_cost"]
    over_cost = prob["over_cost"]
    max_tick = prob["max_tick"]
    cap_main = prob["avg_rolling_cap"]

    target_caps = [cap_main, 0.90 * cap_main, 1.08 * cap_main, None]
    regime_weights = np.array([0.45, 0.20, 0.15, 0.20], dtype=np.float64)

    # Exact raw 3:1 empirical baseline
    raw_fold_pcdfs = []
    for fd in cv_data:
        Q_raw = fd["raw_cdf"]
        if len(fd["eval_si"]) == 0:
            raw_fold_pcdfs.append(np.zeros((0, max_tick + 1), dtype=np.float32))
        else:
            raw_fold_pcdfs.append(Q_raw[fd["eval_si"], fd["eval_wd"]])

    base_score, base_reg = score_fold_pcdfs_on_cv(
        raw_fold_pcdfs,
        cv_data,
        short_cost,
        over_cost,
        max_tick,
        target_caps,
        regime_weights,
    )

    comp_cache = {}

    def get_components(
        eb_mode,
        wd_mode,
        rho_wd,
        kappa_eb,
        rho_day,
        rank_sigma,
        cv_sigma,
        rho_swknd,
        rho_swd_all,
        beta_wd_peer,
        psi_top,
        tweedie_p,
        beta_instock,
        hurdle_peer,
    ):
        key = (
            eb_mode,
            wd_mode,
            round(rho_wd, 4),
            round(kappa_eb, 4),
            round(rho_day, 4),
            round(rank_sigma, 1),
            round(cv_sigma, 1),
            round(rho_swknd, 4),
            round(rho_swd_all, 4),
            round(beta_wd_peer, 4),
            round(psi_top, 4),
            round(tweedie_p, 3),
            round(beta_instock, 4),
            bool(hurdle_peer),
        )
        if key not in comp_cache:
            if len(comp_cache) >= 36:
                comp_cache.clear()
            folds_out = []
            for fd in cv_data:
                alpha_b = (
                    fd["alpha_rob"] if wd_mode == "robust" else fd["alpha_arith"]
                )
                eta_b = (
                    fd["eta_rob"] if wd_mode == "robust" else fd["eta_arith"]
                )
                folds_out.append(
                    compute_component_cdfs(
                        fd["train_hist"],
                        fd["train_days"],
                        fd["train_ranges"],
                        train_wds=train_wds,
                        train_rates=fd["train_rates"],
                        target_rates=fd["target_rates"],
                        max_tick=max_tick,
                        alpha_base=alpha_b,
                        eta_day=eta_b,
                        eb_mode=eb_mode,
                        rho_wd=rho_wd,
                        kappa_eb=kappa_eb,
                        rho_day=rho_day,
                        rank_sigma=rank_sigma,
                        cv_sigma=cv_sigma,
                        rho_swknd=rho_swknd,
                        rho_swd_all=rho_swd_all,
                        beta_wd_peer=beta_wd_peer,
                        psi_top=psi_top,
                        tweedie_p=tweedie_p,
                        beta_instock=beta_instock,
                        hurdle_peer=hurdle_peer,
                    )
                )
            comp_cache[key] = folds_out
        return comp_cache[key]

    def build_fold_pcdfs_nonparam(params):
        (
            eb_mode,
            wd_mode,
            rho_wd,
            kappa_eb,
            rho_day,
            rank_sigma,
            cv_sigma,
            rho_swknd,
            rho_swd_all,
            beta_wd_peer,
            psi_top,
            tweedie_p,
            beta_instock,
            hurdle_peer,
            w1,
            M3,
            gamma_post,
            sigma_drift,
        ) = params
        comps = get_components(
            eb_mode,
            wd_mode,
            rho_wd,
            kappa_eb,
            rho_day,
            rank_sigma,
            cv_sigma,
            rho_swknd,
            rho_swd_all,
            beta_wd_peer,
            psi_top,
            tweedie_p,
            beta_instock,
            hurdle_peer,
        )
        fold_q = [
            mix_and_convolve_cdfs(
                F1,
                F2,
                F3,
                n_sw,
                n_s,
                v_post_s,
                w1=w1,
                M3=M3,
                gamma_post=gamma_post,
                sigma_drift=sigma_drift,
            )
            for (F1, F2, F3, n_sw, n_s, v_post_s) in comps
        ]
        return _mix_q_to_pcdfs(fold_q, cv_data)

    def build_fold_pcdfs_parametric(p_spec):
        (
            family,
            eb_mode,
            wd_mode,
            rho_wd,
            kappa_eb,
            rho_day,
            rho_swknd,
            rho_swd_all,
            psi_top,
            tweedie_p,
            beta_instock,
            m_disp,
            p_disp,
            gamma_post,
            sigma_drift,
        ) = p_spec
        fold_q = []
        for fd in cv_data:
            alpha_b = (
                fd["alpha_rob"] if wd_mode == "robust" else fd["alpha_arith"]
            )
            eta_b = fd["eta_rob"] if wd_mode == "robust" else fd["eta_arith"]
            fold_q.append(
                compute_parametric_hurdle_cdf(
                    fd["train_hist"],
                    fd["train_days"],
                    fd["train_ranges"],
                    train_wds=train_wds,
                    train_rates=fd["train_rates"],
                    target_rates=fd["target_rates"],
                    max_tick=max_tick,
                    alpha_base=alpha_b,
                    eta_day=eta_b,
                    family=family,
                    eb_mode=eb_mode,
                    rho_wd=rho_wd,
                    kappa_eb=kappa_eb,
                    rho_day=rho_day,
                    rho_swknd=rho_swknd,
                    rho_swd_all=rho_swd_all,
                    psi_top=psi_top,
                    tweedie_p=tweedie_p,
                    beta_instock=beta_instock,
                    m_disp=m_disp,
                    p_disp=p_disp,
                    gamma_post=gamma_post,
                    sigma_drift=sigma_drift,
                )
            )
        return _mix_q_to_pcdfs(fold_q, cv_data)

    eval_cache = {}
    best_by_mode = {}
    best_by_hurdle = {}

    def _param_key(params):
        return (
            (params[0], params[1])
            + tuple(round(float(v), 4) for v in params[2:13])
            + (bool(params[13]),)
            + tuple(round(float(v), 4) for v in params[14:])
        )

    def evaluate_nonparam(params):
        key = _param_key(params)
        if key in eval_cache:
            return eval_cache[key]
        pcdfs = build_fold_pcdfs_nonparam(params)
        sc, regs = score_fold_pcdfs_on_cv(
            pcdfs,
            cv_data,
            short_cost,
            over_cost,
            max_tick,
            target_caps,
            regime_weights,
        )
        eval_cache[key] = (sc, regs)
        mode = params[0]
        if mode not in best_by_mode or sc < best_by_mode[mode][0]:
            best_by_mode[mode] = (sc, params)
        hp = bool(params[13])
        if hp not in best_by_hurdle or sc < best_by_hurdle[hp][0]:
            best_by_hurdle[hp] = (sc, params)
        return sc, regs

    # Stage 1: Broad coarse grid over core nonparametric structure
    best_params = (
        "log",
        "robust",
        0.6,
        0.6,
        0.5,
        40.0,
        1000.0,
        0.0,
        0.0,
        0.0,
        0.0,
        1.5,
        0.0,
        False,
        0.5,
        12.0,
        0.0,
        0.0,
    )
    best_score, best_regs = evaluate_nonparam(best_params)

    for eb_mode in ("log", "linear"):
        for rho_wd in (0.0, 0.6, 1.0):
            for kappa_eb in (0.0, 0.6, 1.4):
                if time.monotonic() - t0 > 0.30 * cv_budget_sec:
                    break
                for M3 in (0.0, 5.0, 14.0, 32.0):
                    p = (
                        eb_mode,
                        "robust",
                        rho_wd,
                        kappa_eb,
                        0.5,
                        40.0,
                        1000.0,
                        0.0,
                        0.0,
                        0.0,
                        0.0,
                        1.5,
                        0.0,
                        False,
                        0.5,
                        M3,
                        0.0,
                        0.0,
                    )
                    sc, regs = evaluate_nonparam(p)
                    if sc < best_score - 1e-9:
                        best_score, best_regs, best_params = sc, regs, p

    # Stage 2: Coordinate refinement over all nonparametric hyperparameters
    grids = [
        (14, (0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0)),  # w1
        (15, (0.0, 2.0, 4.0, 8.0, 14.0, 22.0, 34.0, 52.0, 80.0)),  # M3
        (13, (False, True)),  # hurdle_peer
        (11, (1.0, 1.5, 2.0)),  # tweedie_p
        (1, ("robust", "arith")),  # wd_mode
        (2, (0.0, 0.25, 0.5, 0.75, 0.9, 1.0)),  # rho_wd
        (0, ("log", "linear")),  # eb_mode
        (3, (0.0, 0.25, 0.5, 0.8, 1.2, 1.8, 2.5)),  # kappa_eb
        (4, (0.0, 0.5, 1.0)),  # rho_day
        (10, (0.0, 0.35, 0.70)),  # psi_top
        (5, (15.0, 30.0, 60.0, 120.0, 1000.0)),  # rank_sigma
        (6, (30.0, 60.0, 120.0, 1000.0)),  # cv_sigma
        (7, (0.0, 0.25, 0.5, 0.75, 1.0)),  # rho_swknd
        (8, (0.0, 0.25, 0.5, 0.8)),  # rho_swd_all
        (9, (0.0, 0.2, 0.4, 0.6)),  # beta_wd_peer
        (16, (0.0, 0.5, 1.0, 1.5)),  # gamma_post
        (17, (0.0, 0.06, 0.12, 0.20, 0.30)),  # sigma_drift
    ]

    for _sweep in range(2):
        improved = False
        for dim, candidates in grids:
            if time.monotonic() - t0 > 0.60 * cv_budget_sec:
                break
            cur_list = list(best_params)
            for cand in candidates:
                cur_list[dim] = cand
                p = tuple(cur_list)
                sc, regs = evaluate_nonparam(p)
                if sc < best_score - 1e-9:
                    best_score, best_regs, best_params = sc, regs, p
                    improved = True
        if not improved or (time.monotonic() - t0 > 0.60 * cv_budget_sec):
            break

    # Strictly gated check for relative store in-stock rate shift covariate
    if time.monotonic() - t0 < 0.64 * cv_budget_sec:
        cur_list = list(best_params)
        best_bi_sc = best_score
        best_bi_p = best_params
        best_bi_regs = best_regs
        for bi in (-0.30, -0.15, 0.15, 0.30):
            cur_list[12] = bi
            p = tuple(cur_list)
            sc, regs = evaluate_nonparam(p)
            # Require clear improvement (> 0.015 ticks) to adopt non-zero beta_instock
            if sc < best_bi_sc - 0.015:
                best_bi_sc, best_bi_regs, best_bi_p = sc, regs, p
        if best_bi_p != best_params:
            best_score, best_regs, best_params = (
                best_bi_sc,
                best_bi_regs,
                best_bi_p,
            )

    # Also ensure the opposite hurdle_peer variant is locally tuned for diversity
    opp_hp = not bool(best_params[13])
    if time.monotonic() - t0 < 0.68 * cv_budget_sec:
        hp_list = list(best_params)
        hp_list[13] = opp_hp
        hp_p = tuple(hp_list)
        hp_sc, _ = evaluate_nonparam(hp_p)
        for dim, cands in (
            (15, (4.0, 10.0, 20.0, 36.0)),
            (14, (0.0, 0.5, 1.5, 4.0)),
        ):
            if time.monotonic() - t0 > 0.68 * cv_budget_sec:
                break
            cur_l = list(hp_p)
            for cand in cands:
                cur_l[dim] = cand
                pt = tuple(cur_l)
                sc_t, _ = evaluate_nonparam(pt)
                if sc_t < hp_sc - 1e-9:
                    hp_sc, hp_p = sc_t, pt

    # Stage 2b: Tune Parametric Hurdle-Gamma, Hurdle-LogNormal, and Exact Tweedie EB
    (
        b_eb,
        b_wdm,
        b_rwd,
        b_kap,
        b_rday,
        _b_rsig,
        _b_csig,
        b_swk,
        b_swda,
        _b_bwp,
        b_psi,
        b_twp,
        b_bins,
        _b_hp,
        _b_w1,
        _b_M3,
        b_gp,
        b_sd,
    ) = best_params

    param_best = {}
    for fam in ("gamma", "lognormal", "tweedie"):
        if time.monotonic() - t0 > 0.85 * cv_budget_sec:
            break
        best_p_spec = (
            fam,
            b_eb,
            b_wdm,
            b_rwd,
            b_kap,
            b_rday,
            b_swk,
            b_swda,
            b_psi,
            b_twp,
            b_bins,
            12.0,
            1.5,
            b_gp,
            b_sd,
        )
        pcdfs_p = build_fold_pcdfs_parametric(best_p_spec)
        sc_p, regs_p = score_fold_pcdfs_on_cv(
            pcdfs_p,
            cv_data,
            short_cost,
            over_cost,
            max_tick,
            target_caps,
            regime_weights,
        )
        best_p_pcdfs = pcdfs_p

        # Tune dispersion shrinkage m_disp and weekday dispersion power p_disp
        for m_disp in (4.0, 12.0, 30.0, 80.0):
            if time.monotonic() - t0 > 0.85 * cv_budget_sec:
                break
            spec_try = best_p_spec[:11] + (m_disp,) + best_p_spec[12:]
            if spec_try == best_p_spec:
                continue
            pc_try = build_fold_pcdfs_parametric(spec_try)
            sc_try, regs_try = score_fold_pcdfs_on_cv(
                pc_try,
                cv_data,
                short_cost,
                over_cost,
                max_tick,
                target_caps,
                regime_weights,
            )
            if sc_try < sc_p - 1e-9:
                sc_p, regs_p, best_p_spec, best_p_pcdfs = (
                    sc_try,
                    regs_try,
                    spec_try,
                    pc_try,
                )

        for p_disp in (1.0, 1.5, 2.0):
            if time.monotonic() - t0 > 0.85 * cv_budget_sec:
                break
            spec_try = best_p_spec[:12] + (p_disp,) + best_p_spec[13:]
            if spec_try == best_p_spec:
                continue
            pc_try = build_fold_pcdfs_parametric(spec_try)
            sc_try, regs_try = score_fold_pcdfs_on_cv(
                pc_try,
                cv_data,
                short_cost,
                over_cost,
                max_tick,
                target_caps,
                regime_weights,
            )
            if sc_try < sc_p - 1e-9:
                sc_p, regs_p, best_p_spec, best_p_pcdfs = (
                    sc_try,
                    regs_try,
                    spec_try,
                    pc_try,
                )

        for gp_try in (0.0, 0.5, 1.0):
            for sd_try in (0.0, 0.08, 0.16):
                if time.monotonic() - t0 > 0.85 * cv_budget_sec:
                    break
                spec_try = best_p_spec[:13] + (gp_try, sd_try)
                if spec_try == best_p_spec:
                    continue
                pc_try = build_fold_pcdfs_parametric(spec_try)
                sc_try, regs_try = score_fold_pcdfs_on_cv(
                    pc_try,
                    cv_data,
                    short_cost,
                    over_cost,
                    max_tick,
                    target_caps,
                    regime_weights,
                )
                if sc_try < sc_p - 1e-9:
                    sc_p, regs_p, best_p_spec, best_p_pcdfs = (
                        sc_try,
                        regs_try,
                        spec_try,
                        pc_try,
                    )

        param_best[fam] = (sc_p, regs_p, best_p_spec, best_p_pcdfs)

    # Stage 3: Out-of-Fold Diverse Multi-Family Model Ensembling
    cand_specs = []
    cand_pcdfs = []
    cand_scores = []
    seen_nonparam_keys = set()

    def _add_nonparam_cand(p):
        k = _param_key(p)
        if k in seen_nonparam_keys:
            return
        seen_nonparam_keys.add(k)
        pc = build_fold_pcdfs_nonparam(p)
        if k in eval_cache:
            sc_r = eval_cache[k]
        else:
            sc_r = score_fold_pcdfs_on_cv(
                pc,
                cv_data,
                short_cost,
                over_cost,
                max_tick,
                target_caps,
                regime_weights,
            )
        cand_specs.append(("NONPARAM", p))
        cand_pcdfs.append(pc)
        cand_scores.append(sc_r)

    _add_nonparam_cand(best_params)

    # Alternate EB mode nonparametric model
    alt_mode = "linear" if best_params[0] == "log" else "log"
    if alt_mode in best_by_mode:
        _add_nonparam_cand(best_by_mode[alt_mode][1])

    # Alternate hurdle_peer nonparametric model
    if opp_hp in best_by_hurdle:
        _add_nonparam_cand(best_by_hurdle[opp_hp][1])

    # Parametric families: Hurdle-Gamma, Hurdle-LogNormal, Compound Poisson-Gamma (Tweedie)
    for fam in ("gamma", "lognormal", "tweedie"):
        if fam in param_best:
            sc_f, regs_f, spec_f, pc_f = param_best[fam]
            cand_specs.append(("PARAM", spec_f))
            cand_pcdfs.append(pc_f)
            cand_scores.append((sc_f, regs_f))

    # Higher-shrinkage nonparametric variant
    hi_list = list(best_params)
    hi_list[15] = max(14.0, min(90.0, best_params[15] * 2.0 + 5.0))
    hi_list[3] = min(2.5, best_params[3] + 0.5)
    _add_nonparam_cand(tuple(hi_list))

    # More-local nonparametric variant
    lo_list = list(best_params)
    lo_list[15] = max(0.0, best_params[15] * 0.4)
    lo_list[14] = min(16.0, max(1.0, best_params[14] * 2.0))
    _add_nonparam_cand(tuple(lo_list))

    # Raw 3:1 empirical anchor
    cand_specs.append(("RAW_BASELINE", None))
    cand_pcdfs.append(raw_fold_pcdfs)
    cand_scores.append((base_score, base_reg))

    # Start from the single best candidate across all families
    n_cands = len(cand_specs)
    best_single_idx = int(np.argmin([s[0] for s in cand_scores]))
    ens_weights = np.zeros(n_cands, dtype=np.float64)
    ens_weights[best_single_idx] = 1.0
    ens_score, ens_regs = cand_scores[best_single_idx]
    best_overall_single_score = ens_score

    def _blend_pcdfs(wts):
        blend_pcdfs = []
        for f_idx in range(len(cv_data)):
            acc = None
            for m_idx, w_m in enumerate(wts):
                if w_m <= 1e-9:
                    continue
                arr = cand_pcdfs[m_idx][f_idx]
                if acc is None:
                    acc = (np.float32(w_m) * arr).copy()
                else:
                    acc += np.float32(w_m) * arr
            acc[:, -1] = 1.0
            blend_pcdfs.append(acc)
        return blend_pcdfs

    def score_blend(wts):
        return score_fold_pcdfs_on_cv(
            _blend_pcdfs(wts),
            cv_data,
            short_cost,
            over_cost,
            max_tick,
            target_caps,
            regime_weights,
        )

    # Coordinate line search toward simplex vertices
    if time.monotonic() - t0 < 0.94 * cv_budget_sec:
        for step_grid in ((0.12, 0.25, 0.40, 0.55), (0.06, 0.14), (0.03, 0.08)):
            for m_idx in range(n_cands):
                if time.monotonic() - t0 > 0.94 * cv_budget_sec:
                    break
                cur_w = ens_weights.copy()
                for alpha in step_grid:
                    trial = (1.0 - alpha) * cur_w
                    trial[m_idx] += alpha
                    trial /= np.sum(trial)
                    sc, regs = score_blend(trial)
                    if sc < ens_score - 1.5e-4:
                        ens_score, ens_regs, ens_weights = sc, regs, trial
                        cur_w = trial

    # Pairwise weight-transfer refinement on the simplex
    if time.monotonic() - t0 < 0.98 * cv_budget_sec:
        for delta in (0.12, 0.06, 0.03):
            improved_pair = False
            active_idxs = [i for i in range(n_cands) if ens_weights[i] > 1e-6]
            for a in active_idxs:
                if time.monotonic() - t0 > 0.98 * cv_budget_sec:
                    break
                if ens_weights[a] <= 1e-6:
                    continue
                step = min(delta, float(ens_weights[a]))
                for b in range(n_cands):
                    if b == a:
                        continue
                    trial = ens_weights.copy()
                    trial[a] -= step
                    trial[b] += step
                    trial = np.maximum(0.0, trial)
                    trial /= np.sum(trial)
                    sc, regs = score_blend(trial)
                    if sc < ens_score - 1.5e-4:
                        ens_score, ens_regs, ens_weights = sc, regs, trial
                        improved_pair = True
                        break
            if not improved_pair:
                break

    # Clean tiny dust weights
    ens_weights = np.where(ens_weights >= 0.015, ens_weights, 0.0)
    if float(np.sum(ens_weights)) <= 1e-9:
        ens_weights[best_single_idx] = 1.0
    else:
        ens_weights /= float(np.sum(ens_weights))
    ens_pcdfs = _blend_pcdfs(ens_weights)
    ens_score, ens_regs = score_fold_pcdfs_on_cv(
        ens_pcdfs,
        cv_data,
        short_cost,
        over_cost,
        max_tick,
        target_caps,
        regime_weights,
    )

    # Post-ensemble mean-preserving spread calibration
    sigma_ens = 0.0
    if time.monotonic() - t0 < cv_budget_sec:
        for se in (0.04, 0.08, 0.12, 0.18):
            cal_pcdfs = [apply_global_spread_2d(p, se) for p in ens_pcdfs]
            sc_c, regs_c = score_fold_pcdfs_on_cv(
                cal_pcdfs,
                cv_data,
                short_cost,
                over_cost,
                max_tick,
                target_caps,
                regime_weights,
            )
            if sc_c < ens_score - 5e-4:
                ens_score, ens_regs, sigma_ens = sc_c, regs_c, se

    selected_models = [
        (float(w), cand_specs[idx][0], cand_specs[idx][1])
        for idx, w in enumerate(ens_weights)
        if w > 1e-6
    ]

    return {
        "selected_models": selected_models,
        "sigma_ens": sigma_ens,
        "best_single_params": best_params,
        "best_single_score": best_overall_single_score,
        "ens_score": ens_score,
        "ens_regimes": ens_regs.tolist(),
        "baseline_cv_score": base_score,
        "baseline_cv_regimes": base_reg.tolist(),
        "cv_evals": len(eval_cache),
        "cv_time": time.monotonic() - t0,
    }


def _cdf_to_cost_3d(Q_cdf: np.ndarray, short_cost: float, over_cost: float):
    Q64 = np.clip(Q_cdf.astype(np.float64), 0.0, 1.0)
    Q64 = np.maximum.accumulate(Q64, axis=2)
    Q64[:, :, -1] = 1.0
    S, W, Mp1 = Q64.shape
    C0_sw = short_cost * np.sum(1.0 - Q64[:, :, :-1], axis=2)
    delta_sw = (short_cost + over_cost) * Q64[:, :, :-1] - short_cost
    Q_cost = np.empty((S, W, Mp1), dtype=np.float64)
    Q_cost[:, :, 0] = C0_sw
    Q_cost[:, :, 1:] = C0_sw[:, :, None] + np.cumsum(delta_sw, axis=2)
    return Q_cost


def build_final_cost_matrix(prob: dict, cv_info: dict):
    """
    Build exact convex newsvendor cost matrix C_all of shape (n, max_tick + 1)
    on the full training history using the CV-selected multi-family ensemble
    and post-ensemble spread calibration.
    """
    n = prob["n"]
    S = prob["S"]
    M = prob["max_tick"]
    short_cost = prob["short_cost"]
    over_cost = prob["over_cost"]
    history = prob["history"]
    obs_days = prob["obs_days"]
    obs_day_ranges = prob["obs_day_ranges"]
    train_wds = prob["train_wds"]
    full_train_rates = prob["full_train_rates"]
    full_target_rates = prob["full_target_rates"]
    sched_store = prob["sched_store"]
    sched_wd = prob["sched_wd"]
    pi = prob["pi"]
    sigma_ens = float(cv_info.get("sigma_ens", 0.0))
    zero_v = np.zeros(S, dtype=np.float64)

    alpha_arith, alpha_rob, eta_arith, eta_rob = fit_weekday_and_day_factors(
        history, obs_days, train_wds
    )

    C_all = np.zeros((n, M + 1), dtype=np.float64)
    comp_cache = {}

    for weight, kind, params in cv_info["selected_models"]:
        if kind == "RAW_BASELINE":
            Q_raw = build_raw_empirical_cdfs(history, M)
            if sigma_ens > 1e-6:
                Q_raw = apply_predictive_uncertainty(
                    Q_raw, zero_v, 0.0, sigma_ens
                )
            Q_cost = _cdf_to_cost_3d(Q_raw, short_cost, over_cost)
            C_all += weight * Q_cost[sched_store, sched_wd]
            continue

        if kind == "PARAM":
            (
                family,
                eb_mode,
                wd_mode,
                rho_wd,
                kappa_eb,
                rho_day,
                rho_swknd,
                rho_swd_all,
                psi_top,
                tweedie_p,
                beta_instock,
                m_disp,
                p_disp,
                gamma_post,
                sigma_drift,
            ) = params
            alpha_b = alpha_rob if wd_mode == "robust" else alpha_arith
            eta_b = eta_rob if wd_mode == "robust" else eta_arith
            Q_cdf = compute_parametric_hurdle_cdf(
                history,
                obs_days,
                obs_day_ranges,
                train_wds=train_wds,
                train_rates=full_train_rates,
                target_rates=full_target_rates,
                max_tick=M,
                alpha_base=alpha_b,
                eta_day=eta_b,
                family=family,
                eb_mode=eb_mode,
                rho_wd=rho_wd,
                kappa_eb=kappa_eb,
                rho_day=rho_day,
                rho_swknd=rho_swknd,
                rho_swd_all=rho_swd_all,
                psi_top=psi_top,
                tweedie_p=tweedie_p,
                beta_instock=beta_instock,
                m_disp=m_disp,
                p_disp=p_disp,
                gamma_post=gamma_post,
                sigma_drift=sigma_drift,
            )
            if sigma_ens > 1e-6:
                Q_cdf = apply_predictive_uncertainty(
                    Q_cdf, zero_v, 0.0, sigma_ens
                )
            Q_cost = _cdf_to_cost_3d(Q_cdf, short_cost, over_cost)
        else:
            (
                eb_mode,
                wd_mode,
                rho_wd,
                kappa_eb,
                rho_day,
                rank_sigma,
                cv_sigma,
                rho_swknd,
                rho_swd_all,
                beta_wd_peer,
                psi_top,
                tweedie_p,
                beta_instock,
                hurdle_peer,
                w1,
                M3,
                gamma_post,
                sigma_drift,
            ) = params
            s_key = (
                eb_mode,
                wd_mode,
                round(rho_wd, 4),
                round(kappa_eb, 4),
                round(rho_day, 4),
                round(rank_sigma, 1),
                round(cv_sigma, 1),
                round(rho_swknd, 4),
                round(rho_swd_all, 4),
                round(beta_wd_peer, 4),
                round(psi_top, 4),
                round(tweedie_p, 3),
                round(beta_instock, 4),
                bool(hurdle_peer),
            )
            if s_key not in comp_cache:
                alpha_b = alpha_rob if wd_mode == "robust" else alpha_arith
                eta_b = eta_rob if wd_mode == "robust" else eta_arith
                comp_cache[s_key] = compute_component_cdfs(
                    history,
                    obs_days,
                    obs_day_ranges,
                    train_wds=train_wds,
                    train_rates=full_train_rates,
                    target_rates=full_target_rates,
                    max_tick=M,
                    alpha_base=alpha_b,
                    eta_day=eta_b,
                    eb_mode=eb_mode,
                    rho_wd=rho_wd,
                    kappa_eb=kappa_eb,
                    rho_day=rho_day,
                    rank_sigma=rank_sigma,
                    cv_sigma=cv_sigma,
                    rho_swknd=rho_swknd,
                    rho_swd_all=rho_swd_all,
                    beta_wd_peer=beta_wd_peer,
                    psi_top=psi_top,
                    tweedie_p=tweedie_p,
                    beta_instock=beta_instock,
                    hurdle_peer=hurdle_peer,
                )
            F1, F2, F3, n_sw, n_s, v_post_s = comp_cache[s_key]
            Q_cdf = mix_and_convolve_cdfs(
                F1,
                F2,
                F3,
                n_sw,
                n_s,
                v_post_s,
                w1=w1,
                M3=M3,
                gamma_post=gamma_post,
                sigma_drift=sigma_drift,
            )
            if sigma_ens > 1e-6:
                Q_cdf = apply_predictive_uncertainty(
                    Q_cdf, zero_v, 0.0, sigma_ens
                )
            Q_cost = _cdf_to_cost_3d(Q_cdf, short_cost, over_cost)

        chunk = 2048
        for start in range(0, n, chunk):
            end = min(n, start + chunk)
            C_all[start:end] += weight * np.einsum(
                "iw,iwx->ix",
                pi[start:end],
                Q_cost[sched_store[start:end]],
                optimize=True,
            )

    return C_all


# =============================================================================
# Exact Multi-Pass Adaptive PWL LP (HiGHS) with KKT Optimality Certification
# =============================================================================


def _initial_breakpoints(C_all: np.ndarray, short_cost: float, over_cost: float):
    n, Mp1 = C_all.shape
    M = Mp1 - 1
    deltas = np.diff(C_all, axis=1)
    cdfs = (deltas + short_cost) / (short_cost + over_cost)
    q_targets = np.array(
        [
            0.04,
            0.12,
            0.22,
            0.32,
            0.42,
            0.50,
            0.58,
            0.65,
            0.71,
            0.76,
            0.82,
            0.89,
            0.96,
        ],
        dtype=np.float64,
    )
    bp_list = []
    for i in range(n):
        pts = np.searchsorted(cdfs[i], q_targets, side="left")
        pts = np.clip(pts, 0, M)
        bp_list.append(np.unique(np.concatenate(([0, M], pts))))
    return bp_list


def _check_exact_subdiff(x_sol: np.ndarray, bp_list, max_tick: int):
    """
    Returns indices i where [max(0, floor(x_i)-1) .. min(M, ceil(x_i)+1)]
    are NOT all present as breakpoints in bp_list[i].
    When empty, x_sol is provably globally optimal for the exact 1001-tick LP.
    """
    M = max_tick
    need = []
    for i in range(len(x_sol)):
        xi = float(x_sol[i])
        lo_t = max(0, int(math.floor(xi)) - 1)
        hi_t = min(M, int(math.ceil(xi)) + 1)
        bp_set = bp_list[i]
        L = len(bp_set)
        pos_lo = int(np.searchsorted(bp_set, lo_t))
        pos_hi = int(np.searchsorted(bp_set, hi_t))
        if not (
            pos_lo < L
            and pos_hi < L
            and int(bp_set[pos_lo]) == lo_t
            and int(bp_set[pos_hi]) == hi_t
            and (pos_hi - pos_lo == hi_t - lo_t)
        ):
            need.append(i)
    return need


def _merge_flat_segments(c_row: np.ndarray, bps: np.ndarray):
    widths = np.diff(bps).astype(np.float64)
    slopes = (c_row[bps[1:]] - c_row[bps[:-1]]) / widths
    if len(slopes) <= 1:
        return widths, slopes
    slopes = np.maximum.accumulate(slopes)

    m_w = [widths[0]]
    m_s = [slopes[0]]
    for k in range(1, len(slopes)):
        if slopes[k] - m_s[-1] <= 1e-11:
            new_w = m_w[-1] + widths[k]
            m_s[-1] = (m_s[-1] * m_w[-1] + slopes[k] * widths[k]) / new_w
            m_w[-1] = new_w
        else:
            m_w.append(widths[k])
            m_s.append(slopes[k])
    return np.asarray(m_w, dtype=np.float64), np.asarray(m_s, dtype=np.float64)


def _solve_pwl_lp_once(prob: dict, C_all: np.ndarray, bp_list, time_limit: float):
    """
    Build and solve separable convex PWL LP via direct highspy (preferred)
    or scipy.optimize.linprog(method='highs').
    """
    n = prob["n"]
    M = prob["max_tick"]
    ramp = float(prob["ramp_ticks"])
    store_chains = prob["store_chains"]
    date_items = prob["date_items"]
    daily_caps = prob["daily_caps"]
    rolling_caps = prob["rolling_caps"]

    seg_i = []
    seg_w = []
    seg_s = []
    total_segs = 0
    for i in range(n):
        w_arr, s_arr = _merge_flat_segments(C_all[i], bp_list[i])
        k = len(w_arr)
        seg_i.append(np.full(k, i, dtype=np.int32))
        seg_w.append(w_arr)
        seg_s.append(s_arr)
        total_segs += k

    seg_i_all = np.concatenate(seg_i)
    seg_w_all = np.concatenate(seg_w)
    seg_s_all = np.concatenate(seg_s)
    num_vars = n + total_segs

    c_vec = np.zeros(num_vars, dtype=np.float64)
    c_vec[n:] = seg_s_all

    lb = np.zeros(num_vars, dtype=np.float64)
    ub = np.empty(num_vars, dtype=np.float64)
    ub[:n] = float(M)
    ub[n:] = seg_w_all

    eq_rows = np.concatenate([np.arange(n, dtype=np.int32), seg_i_all])
    eq_cols = np.concatenate(
        [np.arange(n, dtype=np.int32), np.arange(n, num_vars, dtype=np.int32)]
    )
    eq_vals = np.concatenate(
        [
            np.ones(n, dtype=np.float64),
            -np.ones(total_segs, dtype=np.float64),
        ]
    )

    ramp_i1 = []
    ramp_i2 = []
    for chain in store_chains:
        if len(chain) >= 2:
            ramp_i1.extend(chain[:-1])
            ramp_i2.extend(chain[1:])
    n_ramps = len(ramp_i1)
    i1_arr = np.asarray(ramp_i1, dtype=np.int32)
    i2_arr = np.asarray(ramp_i2, dtype=np.int32)

    cap_col_lists = []
    cap_rhs_vals = []
    for di, cap in daily_caps:
        cols = date_items[di]
        if cols:
            cap_col_lists.append(np.asarray(cols, dtype=np.int32))
            cap_rhs_vals.append(float(cap))
    for d_idxs, cap in rolling_caps:
        cols = []
        for di in d_idxs:
            cols.extend(date_items[di])
        if cols:
            cap_col_lists.append(np.asarray(cols, dtype=np.int32))
            cap_rhs_vals.append(float(cap))

    c0_const = float(np.sum(C_all[:, 0]))

    # Path 1: Direct highspy (ranged ramp rows + explicit threads=2)
    if HAS_HIGHSPY and HAS_SCIPY:
        try:
            rows_h = [eq_rows]
            cols_h = [eq_cols]
            vals_h = [eq_vals]
            lhs_h = [np.zeros(n, dtype=np.float64)]
            rhs_h = [np.zeros(n, dtype=np.float64)]
            r_idx = n

            if n_ramps > 0:
                r_arr = np.arange(r_idx, r_idx + n_ramps, dtype=np.int32)
                rows_h.append(np.concatenate([r_arr, r_arr]))
                cols_h.append(np.concatenate([i2_arr, i1_arr]))
                vals_h.append(
                    np.concatenate(
                        [
                            np.ones(n_ramps, dtype=np.float64),
                            -np.ones(n_ramps, dtype=np.float64),
                        ]
                    )
                )
                lhs_h.append(np.full(n_ramps, -ramp, dtype=np.float64))
                rhs_h.append(np.full(n_ramps, ramp, dtype=np.float64))
                r_idx += n_ramps

            inf = highspy.kHighsInf
            for cols_c, cap_v in zip(cap_col_lists, cap_rhs_vals):
                k = len(cols_c)
                rows_h.append(np.full(k, r_idx, dtype=np.int32))
                cols_h.append(cols_c)
                vals_h.append(np.ones(k, dtype=np.float64))
                lhs_h.append(np.array([-inf], dtype=np.float64))
                rhs_h.append(np.array([cap_v], dtype=np.float64))
                r_idx += 1

            A_csc = sparse.csc_matrix(
                (
                    np.concatenate(vals_h),
                    (np.concatenate(rows_h), np.concatenate(cols_h)),
                ),
                shape=(r_idx, num_vars),
            )
            h = highspy.Highs()
            h.setOptionValue("output_flag", False)
            h.setOptionValue("threads", 2)
            h.setOptionValue("time_limit", float(max(5.0, time_limit)))

            lp = highspy.HighsLp()
            lp.num_col_ = num_vars
            lp.num_row_ = r_idx
            lp.sense_ = highspy.ObjSense.kMinimize
            lp.col_cost_ = c_vec
            lp.col_lower_ = lb
            lp.col_upper_ = ub
            lp.row_lower_ = np.concatenate(lhs_h)
            lp.row_upper_ = np.concatenate(rhs_h)
            if hasattr(lp.a_matrix_, "format_"):
                lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
            lp.a_matrix_.start_ = A_csc.indptr.astype(np.int32)
            lp.a_matrix_.index_ = A_csc.indices.astype(np.int32)
            lp.a_matrix_.value_ = A_csc.data.astype(np.float64)
            h.passModel(lp)
            h.run()

            status = h.getModelStatus()
            info = h.getInfo()
            primal_ok = (
                status == highspy.HighsModelStatus.kOptimal
                or info.primal_solution_status
                == highspy.SolutionStatus.kSolutionStatusFeasible
            )
            if primal_ok:
                sol = h.getSolution()
                x_sol = np.asarray(sol.col_value[:n], dtype=np.float64)
                if np.all(np.isfinite(x_sol)):
                    obj_val = float(h.getObjectiveValue()) + c0_const
                    return True, x_sol, obj_val
        except Exception:
            pass

    # Path 2: scipy.optimize.linprog(method='highs')
    if HAS_SCIPY:
        ub_rows = []
        ub_cols = []
        ub_vals = []
        ub_rhs = []
        r_idx = 0

        if n_ramps > 0:
            r1 = np.arange(r_idx, r_idx + n_ramps, dtype=np.int32)
            r2 = np.arange(r_idx + n_ramps, r_idx + 2 * n_ramps, dtype=np.int32)
            ub_rows.append(np.concatenate([r1, r1, r2, r2]))
            ub_cols.append(np.concatenate([i2_arr, i1_arr, i1_arr, i2_arr]))
            ub_vals.append(
                np.concatenate(
                    [
                        np.ones(n_ramps, dtype=np.float64),
                        -np.ones(n_ramps, dtype=np.float64),
                        np.ones(n_ramps, dtype=np.float64),
                        -np.ones(n_ramps, dtype=np.float64),
                    ]
                )
            )
            ub_rhs.append(np.full(2 * n_ramps, ramp, dtype=np.float64))
            r_idx += 2 * n_ramps

        for cols_c, cap_v in zip(cap_col_lists, cap_rhs_vals):
            k = len(cols_c)
            ub_rows.append(np.full(k, r_idx, dtype=np.int32))
            ub_cols.append(cols_c)
            ub_vals.append(np.ones(k, dtype=np.float64))
            ub_rhs.append(np.array([cap_v], dtype=np.float64))
            r_idx += 1

        A_eq = sparse.csc_matrix(
            (eq_vals, (eq_rows, eq_cols)), shape=(n, num_vars)
        )
        b_eq = np.zeros(n, dtype=np.float64)
        A_ub = sparse.csc_matrix(
            (
                np.concatenate(ub_vals),
                (np.concatenate(ub_rows), np.concatenate(ub_cols)),
            ),
            shape=(r_idx, num_vars),
        )
        b_ub = np.concatenate(ub_rhs)
        bounds = np.column_stack((lb, ub))

        for method in ("highs", "highs-ds", "highs-ipm"):
            try:
                res = linprog(
                    c_vec,
                    A_ub=A_ub,
                    b_ub=b_ub,
                    A_eq=A_eq,
                    b_eq=b_eq,
                    bounds=bounds,
                    method=method,
                    options={
                        "presolve": True,
                        "time_limit": float(max(5.0, time_limit)),
                    },
                )
                if res.success and res.x is not None:
                    x_sol = np.asarray(res.x[:n], dtype=np.float64)
                    if np.all(np.isfinite(x_sol)):
                        obj_val = float(res.fun) + c0_const
                        return True, x_sol, obj_val
            except Exception:
                continue

    return False, None, float("inf")


def solve_exact_pwl_lp(prob: dict, C_all: np.ndarray, time_budget: float):
    """
    Adaptive multi-pass PWL LP (up to 5 passes) with monotonic breakpoint
    refinement until every variable's KKT subdifferential matches the exact
    1001-tick convex cost curve.
    """
    t0 = time.monotonic()
    n, Mp1 = C_all.shape
    M = Mp1 - 1

    base_bps = _initial_breakpoints(C_all, prob["short_cost"], prob["over_cost"])
    cur_bps = base_bps

    ok, x_sol, obj_val = _solve_pwl_lp_once(
        prob, C_all, cur_bps, time_limit=max(10.0, 0.30 * time_budget)
    )
    if not ok or x_sol is None:
        return False, None, float("inf"), False

    certified = False
    for pass_num in (2, 3, 4, 5):
        need_refine = _check_exact_subdiff(x_sol, cur_bps, M)
        if not need_refine:
            certified = True
            break
        rem = time_budget - (time.monotonic() - t0)
        if rem < 8.0:
            break

        need_set = set(need_refine)
        next_bps = []
        for i in range(n):
            c = int(round(float(x_sol[i])))
            if pass_num == 2:
                lo = max(0, c - 4)
                hi = min(M, c + 4)
                dense = np.arange(lo, hi + 1, dtype=np.int32)
                anchors = np.clip(
                    np.array(
                        [c - 32, c - 16, c - 8, c + 8, c + 16, c + 32],
                        dtype=np.int32,
                    ),
                    0,
                    M,
                )
                pts = np.unique(
                    np.concatenate((cur_bps[i], dense, anchors))
                )
            else:
                if i in need_set:
                    lo = max(0, c - 16)
                    hi = min(M, c + 16)
                    dense = np.arange(lo, hi + 1, dtype=np.int32)
                    pts = np.unique(np.concatenate((cur_bps[i], dense)))
                else:
                    pts = cur_bps[i]
            next_bps.append(pts)

        cur_bps = next_bps
        alloc = rem if pass_num == 5 else max(10.0, 0.60 * rem)
        ok_p, x_p, obj_p = _solve_pwl_lp_once(
            prob, C_all, cur_bps, time_limit=alloc
        )
        if ok_p and x_p is not None:
            x_sol, obj_val = x_p, obj_p
        else:
            break

    if not certified:
        certified = len(_check_exact_subdiff(x_sol, cur_bps, M)) == 0

    return True, x_sol, obj_val, certified


# =============================================================================
# Fallback Optimizer: Pure-NumPy Exact Convex-Chain DP Lagrangian Dual
# =============================================================================


def solve_convex_chain_dp(
    C_all: np.ndarray,
    store_chains,
    sched_date: np.ndarray,
    date_prices: np.ndarray,
    ramp_ticks: int,
):
    n, Mp1 = C_all.shape
    M = Mp1 - 1
    R = ramp_ticks
    x_grid = np.arange(Mp1, dtype=np.float64)
    x_out = np.empty(n, dtype=np.int32)
    lag_val = 0.0

    for chain in store_chains:
        L = len(chain)
        if L == 0:
            continue
        best_y = np.empty(L, dtype=np.int32)
        i0 = chain[0]
        dp_prev = C_all[i0] + date_prices[sched_date[i0]] * x_grid
        best_y[0] = int(np.argmin(dp_prev))

        for k in range(1, L):
            ik = chain[k]
            y_star = int(best_y[k - 1])
            h = np.full(Mp1, dp_prev[y_star], dtype=np.float64)
            left_end = y_star - R
            if left_end > 0:
                h[:left_end] = dp_prev[R : R + left_end]
            right_start = y_star + R + 1
            if right_start <= M:
                h[right_start:] = dp_prev[right_start - R : Mp1 - R]
            dp_curr = h + C_all[ik] + date_prices[sched_date[ik]] * x_grid
            best_y[k] = int(np.argmin(dp_curr))
            dp_prev = dp_curr

        lag_val += float(dp_prev[best_y[L - 1]])
        curr_x = int(best_y[L - 1])
        x_out[chain[L - 1]] = curr_x
        for k in range(L - 2, -1, -1):
            by = int(best_y[k])
            if by < curr_x - R:
                curr_x = curr_x - R
            elif by > curr_x + R:
                curr_x = curr_x + R
            else:
                curr_x = by
            x_out[chain[k]] = curr_x

    return x_out, lag_val


def solve_lagrangian_fallback(prob: dict, C_all: np.ndarray, time_budget: float):
    t0 = time.monotonic()
    n = prob["n"]
    n_dates = len(prob["all_dates"])
    daily_caps = prob["daily_caps"]
    rolling_caps = prob["rolling_caps"]
    sched_date = prob["sched_date"]
    store_chains = prob["store_chains"]
    ramp_ticks = prob["ramp_ticks"]

    lam = np.zeros(len(daily_caps), dtype=np.float64)
    mu = np.zeros(len(rolling_caps), dtype=np.float64)
    g_lam_sq = np.full(len(daily_caps), 1e-6, dtype=np.float64)
    g_mu_sq = np.full(len(rolling_caps), 1e-6, dtype=np.float64)

    cap_d_idx = np.array([d for d, _ in daily_caps], dtype=np.int32)
    cap_d_val = np.array([c for _, c in daily_caps], dtype=np.float64)
    cap_r_val = np.array([c for _, c in rolling_caps], dtype=np.float64)

    x_avg = np.zeros(n, dtype=np.float64)
    avg_wt = 0.0
    best_dual = -1e30
    x_it = np.zeros(n, dtype=np.int32)

    for it in range(260):
        if time.monotonic() - t0 > time_budget:
            break
        date_prices = np.zeros(n_dates, dtype=np.float64)
        for k, (di, _c) in enumerate(daily_caps):
            date_prices[di] += lam[k]
        for r, (d_idxs, _c) in enumerate(rolling_caps):
            mr = mu[r]
            if mr > 0.0:
                for di in d_idxs:
                    date_prices[di] += mr

        x_it, lag_val = solve_convex_chain_dp(
            C_all, store_chains, sched_date, date_prices, ramp_ticks
        )
        dual_val = (
            lag_val
            - float(np.dot(lam, cap_d_val))
            - float(np.dot(mu, cap_r_val))
        )
        if dual_val > best_dual:
            best_dual = dual_val

        if it >= 30:
            w_it = float(it - 29)
            x_avg += w_it * x_it
            avg_wt += w_it

        day_sums = np.bincount(
            sched_date, weights=x_it.astype(np.float64), minlength=n_dates
        )
        g_lam = day_sums[cap_d_idx] - cap_d_val
        g_mu = np.array(
            [sum(day_sums[di] for di in d_idxs) for d_idxs, _ in rolling_caps],
            dtype=np.float64,
        ) - cap_r_val

        g_lam_n = g_lam / np.maximum(cap_d_val / 100.0, 1.0)
        g_mu_n = g_mu / np.maximum(cap_r_val / 100.0, 1.0)

        g_lam_sq += g_lam_n * g_lam_n
        g_mu_sq += g_mu_n * g_mu_n
        lr = 0.25 / math.sqrt(1.0 + 0.02 * it)
        lam = np.maximum(0.0, lam + lr * g_lam_n / np.sqrt(g_lam_sq))
        mu = np.maximum(0.0, mu + lr * g_mu_n / np.sqrt(g_mu_sq))

    x_sol = (x_avg / avg_wt) if avg_wt > 0.0 else x_it.astype(np.float64)
    return x_sol, best_dual


# =============================================================================
# Feasibility Repair, Exact Integer Polishing & Strict Verification
# =============================================================================


def _build_chain_neighbors(n: int, store_chains):
    prev_idx = np.full(n, -1, dtype=np.int32)
    next_idx = np.full(n, -1, dtype=np.int32)
    item_store_chain = [None] * n
    for chain in store_chains:
        L = len(chain)
        for k, idx in enumerate(chain):
            item_store_chain[idx] = chain
            if k > 0:
                prev_idx[idx] = chain[k - 1]
            if k + 1 < L:
                next_idx[idx] = chain[k + 1]
    return prev_idx, next_idx, item_store_chain


def _downward_ramp_repair_chain(x: np.ndarray, chain, ramp: int):
    L = len(chain)
    for k in range(1, L):
        i_prev = chain[k - 1]
        i_curr = chain[k]
        if x[i_curr] > x[i_prev] + ramp:
            x[i_curr] = x[i_prev] + ramp
    for k in range(L - 2, -1, -1):
        i_curr = chain[k]
        i_next = chain[k + 1]
        if x[i_curr] > x[i_next] + ramp:
            x[i_curr] = x[i_next] + ramp


def repair_and_polish_integer(
    x_cont: np.ndarray, prob: dict, C_all: np.ndarray
):
    """
    Convert continuous solution x_cont to a 100% feasible integer solution
    and polish via exact +1, -1, same-date swaps, cross-date swaps across
    binding rolling windows, and arbitrary-length contiguous tight-ramp
    block moves (+1 and -1).
    """
    n = prob["n"]
    M = prob["max_tick"]
    R = prob["ramp_ticks"]
    n_dates = len(prob["all_dates"])
    sched_date = prob["sched_date"]
    date_items = prob["date_items"]
    store_chains = prob["store_chains"]
    daily_caps = prob["daily_caps"]
    rolling_caps = prob["rolling_caps"]

    prev_idx, next_idx, item_chain = _build_chain_neighbors(n, store_chains)

    day_cap = np.full(n_dates, 10**12, dtype=np.int64)
    for di, cap in daily_caps:
        day_cap[di] = min(day_cap[di], cap)

    date_to_rolls = [[] for _ in range(n_dates)]
    n_rolls = len(rolling_caps)
    roll_cap = np.empty(n_rolls, dtype=np.int64)
    for r, (d_idxs, cap) in enumerate(rolling_caps):
        roll_cap[r] = cap
        for di in d_idxs:
            date_to_rolls[di].append(r)

    # Step 1: Snap values within 1e-6 of integer, clip, and floor
    x_clip = np.clip(x_cont, 0.0, float(M))
    x_rnd = np.round(x_clip)
    x_snap = np.where(np.abs(x_clip - x_rnd) < 1e-6, x_rnd, x_clip)
    x_int = np.floor(x_snap).astype(np.int64)

    # Step 2: Downward ramp repair (never increases sums)
    for chain in store_chains:
        if len(chain) >= 2:
            _downward_ramp_repair_chain(x_int, chain, R)

    # Step 3: Repair any capacity excess
    day_sum = np.bincount(sched_date, weights=x_int, minlength=n_dates).astype(
        np.int64
    )
    roll_sum = np.array(
        [sum(day_sum[di] for di in d_idxs) for d_idxs, _ in rolling_caps],
        dtype=np.int64,
    )

    def can_dec_ramp(i: int) -> bool:
        xi = int(x_int[i])
        if xi <= 0:
            return False
        pi = int(prev_idx[i])
        if pi >= 0 and x_int[pi] - (xi - 1) > R:
            return False
        ni = int(next_idx[i])
        if ni >= 0 and x_int[ni] - (xi - 1) > R:
            return False
        return True

    def can_inc_ramp(i: int) -> bool:
        xi = int(x_int[i])
        if xi >= M:
            return False
        pi = int(prev_idx[i])
        if pi >= 0 and (xi + 1) - x_int[pi] > R:
            return False
        ni = int(next_idx[i])
        if ni >= 0 and (xi + 1) - x_int[ni] > R:
            return False
        return True

    def apply_delta(i: int, d_val: int):
        x_int[i] += d_val
        di = int(sched_date[i])
        day_sum[di] += d_val
        for r in date_to_rolls[di]:
            roll_sum[r] += d_val

    while True:
        over_days = np.where(day_sum > day_cap)[0]
        if len(over_days) > 0:
            di = int(
                over_days[np.argmax(day_sum[over_days] - day_cap[over_days])]
            )
            cands = date_items[di]
        else:
            over_rolls = np.where(roll_sum > roll_cap)[0]
            if len(over_rolls) == 0:
                break
            r = int(
                over_rolls[
                    np.argmax(roll_sum[over_rolls] - roll_cap[over_rolls])
                ]
            )
            cands = []
            for di in rolling_caps[r][0]:
                cands.extend(date_items[di])

        best_i = -1
        best_cost_inc = float("inf")
        for i in cands:
            if can_dec_ramp(i):
                xi = int(x_int[i])
                c_inc = C_all[i, xi - 1] - C_all[i, xi]
                if c_inc < best_cost_inc:
                    best_cost_inc = c_inc
                    best_i = i

        if best_i >= 0:
            apply_delta(best_i, -1)
        else:
            pos_cands = [i for i in cands if x_int[i] > 0]
            if not pos_cands:
                break
            pick = min(
                pos_cands,
                key=lambda i: C_all[i, int(x_int[i]) - 1]
                - C_all[i, int(x_int[i])],
            )
            chain = item_chain[pick]
            old_vals = [(idx, int(x_int[idx])) for idx in chain]
            x_int[pick] -= 1
            _downward_ramp_repair_chain(x_int, chain, R)
            for idx, ov in old_vals:
                dv = int(x_int[idx]) - ov
                if dv != 0:
                    di = int(sched_date[idx])
                    day_sum[di] += dv
                    for r in date_to_rolls[di]:
                        roll_sum[r] += dv

    # -------------------------------------------------------------------------
    # Exact Integer Polishing
    # -------------------------------------------------------------------------
    def has_cap_slack(di: int) -> bool:
        if day_sum[di] >= day_cap[di]:
            return False
        for r in date_to_rolls[di]:
            if roll_sum[r] >= roll_cap[r]:
                return False
        return True

    def can_inc_block_caps(block) -> bool:
        day_add = {}
        roll_add = {}
        for idx in block:
            if int(x_int[idx]) >= M:
                return False
            di = int(sched_date[idx])
            nd = day_add.get(di, 0) + 1
            if day_sum[di] + nd > day_cap[di]:
                return False
            day_add[di] = nd
            for r in date_to_rolls[di]:
                nr = roll_add.get(r, 0) + 1
                if roll_sum[r] + nr > roll_cap[r]:
                    return False
                roll_add[r] = nr
        return True

    def greedy_inc_pass():
        heap = []
        for i in range(n):
            di = int(sched_date[i])
            if can_inc_ramp(i) and has_cap_slack(di):
                xi = int(x_int[i])
                dc = C_all[i, xi + 1] - C_all[i, xi]
                if dc < -1e-12:
                    heapq.heappush(heap, (dc, i, xi))
        moves = 0
        while heap:
            dc, i, xi_snap = heapq.heappop(heap)
            if int(x_int[i]) != xi_snap:
                continue
            di = int(sched_date[i])
            if not (can_inc_ramp(i) and has_cap_slack(di)):
                continue
            apply_delta(i, +1)
            moves += 1
            for nb in (i, int(prev_idx[i]), int(next_idx[i])):
                if nb >= 0 and can_inc_ramp(nb):
                    d_nb = int(sched_date[nb])
                    if has_cap_slack(d_nb):
                        xnb = int(x_int[nb])
                        dc_nb = C_all[nb, xnb + 1] - C_all[nb, xnb]
                        if dc_nb < -1e-12:
                            heapq.heappush(heap, (dc_nb, nb, xnb))
        return moves

    def greedy_dec_pass():
        moves = 0
        for i in range(n):
            while can_dec_ramp(i):
                xi = int(x_int[i])
                if C_all[i, xi - 1] - C_all[i, xi] < -1e-12:
                    apply_delta(i, -1)
                    moves += 1
                else:
                    break
        return moves

    greedy_inc_pass()
    greedy_dec_pass()

    roll_date_sets = [set(d_idxs) for d_idxs, _ in rolling_caps]

    for _outer in range(12):
        swaps = 0

        # 1. Same-date 1-for-1 swaps
        for di in range(n_dates):
            items = date_items[di]
            if len(items) < 2:
                continue
            while True:
                best_inc_j = -1
                best_inc_dc = 0.0
                best_dec_i = -1
                best_dec_dc = 0.0
                for idx in items:
                    xi = int(x_int[idx])
                    if can_inc_ramp(idx):
                        dc_p = C_all[idx, xi + 1] - C_all[idx, xi]
                        if best_inc_j < 0 or dc_p < best_inc_dc:
                            best_inc_dc = dc_p
                            best_inc_j = idx
                    if can_dec_ramp(idx):
                        dc_m = C_all[idx, xi - 1] - C_all[idx, xi]
                        if best_dec_i < 0 or dc_m < best_dec_dc:
                            best_dec_dc = dc_m
                            best_dec_i = idx
                if (
                    best_inc_j >= 0
                    and best_dec_i >= 0
                    and best_inc_j != best_dec_i
                    and (best_inc_dc + best_dec_dc) < -1e-11
                ):
                    if (
                        best_dec_i == int(prev_idx[best_inc_j])
                        or best_dec_i == int(next_idx[best_inc_j])
                    ) and abs(
                        (int(x_int[best_inc_j]) + 1)
                        - (int(x_int[best_dec_i]) - 1)
                    ) > R:
                        break
                    apply_delta(best_inc_j, +1)
                    apply_delta(best_dec_i, -1)
                    swaps += 1
                else:
                    break

        # 2. Repeated cross-date swaps across binding rolling windows
        for d2 in range(n_dates):
            for _step in range(25):
                if day_sum[d2] >= day_cap[d2]:
                    break
                tight_rolls = [
                    r for r in date_to_rolls[d2] if roll_sum[r] >= roll_cap[r]
                ]
                if not tight_rolls:
                    break
                donor_dates = set(roll_date_sets[tight_rolls[0]])
                for r in tight_rolls[1:]:
                    donor_dates &= roll_date_sets[r]
                donor_dates.discard(d2)
                if not donor_dates:
                    break

                best_j = -1
                best_j_dc = 1e30
                for j in date_items[d2]:
                    if can_inc_ramp(j):
                        xj = int(x_int[j])
                        dc = C_all[j, xj + 1] - C_all[j, xj]
                        if dc < best_j_dc:
                            best_j_dc = dc
                            best_j = j
                if best_j < 0:
                    break

                best_i = -1
                best_i_dc = 1e30
                pj = int(prev_idx[best_j])
                nj = int(next_idx[best_j])
                for d1 in donor_dates:
                    for i in date_items[d1]:
                        if not can_dec_ramp(i):
                            continue
                        if i == pj or i == nj:
                            if (
                                abs(
                                    (int(x_int[best_j]) + 1)
                                    - (int(x_int[i]) - 1)
                                )
                                > R
                            ):
                                continue
                        xi = int(x_int[i])
                        dc = C_all[i, xi - 1] - C_all[i, xi]
                        if dc < best_i_dc:
                            best_i_dc = dc
                            best_i = i

                if best_i >= 0 and (best_j_dc + best_i_dc) < -1e-11:
                    apply_delta(best_j, +1)
                    apply_delta(best_i, -1)
                    swaps += 1
                else:
                    break

        # 3. Arbitrary-length contiguous tight-ramp block moves (+1 and -1)
        for chain in store_chains:
            L = len(chain)
            if L < 2:
                continue
            for k in range(L):
                ik = chain[k]
                # Minimal upward-closure block containing chain[k]
                if int(x_int[ik]) < M:
                    l_pos = k
                    while (
                        l_pos > 0
                        and int(x_int[chain[l_pos]])
                        - int(x_int[chain[l_pos - 1]])
                        == R
                    ):
                        l_pos -= 1
                    r_pos = k
                    while (
                        r_pos + 1 < L
                        and int(x_int[chain[r_pos]])
                        - int(x_int[chain[r_pos + 1]])
                        == R
                    ):
                        r_pos += 1
                    if r_pos > l_pos:
                        block = chain[l_pos : r_pos + 1]
                        if can_inc_block_caps(block):
                            dc = 0.0
                            for idx in block:
                                xv = int(x_int[idx])
                                dc += C_all[idx, xv + 1] - C_all[idx, xv]
                            if dc < -1e-11:
                                for idx in block:
                                    apply_delta(idx, +1)
                                swaps += 1

                # Minimal downward-closure block containing chain[k]
                if int(x_int[ik]) > 0:
                    l_pos = k
                    while (
                        l_pos > 0
                        and int(x_int[chain[l_pos - 1]])
                        - int(x_int[chain[l_pos]])
                        == R
                    ):
                        l_pos -= 1
                    r_pos = k
                    while (
                        r_pos + 1 < L
                        and int(x_int[chain[r_pos + 1]])
                        - int(x_int[chain[r_pos]])
                        == R
                    ):
                        r_pos += 1
                    if r_pos > l_pos:
                        block = chain[l_pos : r_pos + 1]
                        if all(int(x_int[idx]) > 0 for idx in block):
                            dc = 0.0
                            for idx in block:
                                xv = int(x_int[idx])
                                dc += C_all[idx, xv - 1] - C_all[idx, xv]
                            if dc < -1e-11:
                                for idx in block:
                                    apply_delta(idx, -1)
                                swaps += 1

        m1 = greedy_inc_pass()
        m2 = greedy_dec_pass()
        if swaps == 0 and m1 == 0 and m2 == 0:
            break

    return x_int


def verify_solution(decisions, inst: dict):
    """
    Independent strict verifier matching problem.md rules.
    Raises AssertionError if any single constraint or format check fails.
    """
    schedule = inst["schedule"]
    n = len(schedule)
    max_tick = int(inst.get("max_tick", 1000))
    ramp_ticks = int(inst.get("ramp_ticks", 60))

    assert len(decisions) == n, f"Expected {n} decisions, got {len(decisions)}"
    for idx, v in enumerate(decisions):
        assert type(v) is int, f"Decision[{idx}] is not plain int: {type(v)}"
        assert 0 <= v <= max_tick, f"Decision[{idx}]={v} out of [0, {max_tick}]"

    by_store = defaultdict(list)
    by_date = defaultdict(int)
    for idx, (sid, d_str, _wd) in enumerate(schedule):
        by_store[str(sid)].append((d_str, idx))
        by_date[d_str] += decisions[idx]

    for sid, items in by_store.items():
        items.sort(key=lambda x: (x[0], x[1]))
        for k in range(1, len(items)):
            i1 = items[k - 1][1]
            i2 = items[k][1]
            diff = abs(decisions[i2] - decisions[i1])
            assert (
                diff <= ramp_ticks
            ), f"Ramp violation store={sid}: |{decisions[i2]}-{decisions[i1]}|={diff}>{ramp_ticks}"

    for d_str, cap in inst.get("capacity_ticks", {}).items():
        tot = by_date.get(d_str, 0)
        assert tot <= int(cap), f"Daily cap violation {d_str}: {tot}>{cap}"

    for w_idx, (window_dates, cap) in enumerate(inst.get("rolling", [])):
        tot = sum(by_date.get(d_str, 0) for d_str in window_dates)
        assert tot <= int(cap), f"Rolling cap violation #{w_idx}: {tot}>{cap}"


# =============================================================================
# Main entry point
# =============================================================================


def main():
    t_start = time.monotonic()
    if len(sys.argv) != 3:
        sys.stderr.write("Usage: solver.py INSTANCE_JSON OUTPUT_JSON\n")
        sys.exit(1)

    instance_path = sys.argv[1]
    output_path = sys.argv[2]

    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    inst, instance_sha256 = load_instance(instance_path)
    prob = prepare_problem_structures(inst)

    usable = max(30.0, float(seconds_left) - 45.0)
    cv_budget = min(140.0, 0.28 * usable)

    # 1. Cross-validated multi-family Empirical Bayes + simplex ensembling
    cv_info = select_best_models(prob, cv_budget_sec=cv_budget)

    # 2. Build exact 1001-tick schedule-aligned convex cost matrix
    C_all = build_final_cost_matrix(prob, cv_info)

    # 3. Solve exact multi-pass PWL LP (with pure-NumPy convex-chain DP fallback)
    elapsed = time.monotonic() - t_start
    lp_budget = min(280.0, max(25.0, usable - elapsed - 20.0))

    solver_used = "highs_exact_pwl_lp"
    ok, x_cont, lb_obj, certified = solve_exact_pwl_lp(
        prob, C_all, time_budget=lp_budget
    )
    if not ok or x_cont is None:
        solver_used = "numpy_convex_chain_lagrangian"
        certified = False
        rem_fb = max(15.0, usable - (time.monotonic() - t_start) - 15.0)
        x_cont, lb_obj = solve_lagrangian_fallback(
            prob, C_all, time_budget=min(120.0, rem_fb)
        )

    # 4. Feasibility-guaranteed integer rounding, repair & exact polishing
    x_int = repair_and_polish_integer(x_cont, prob, C_all)
    decisions = [int(v) for v in x_int.tolist()]

    # 5. Strict independent verification
    verify_solution(decisions, inst)

    # Compute predicted surrogate objective for diagnostic logging only
    n = prob["n"]
    tpu = prob["ticks_per_unit"]
    int_obj = float(np.sum(C_all[np.arange(n, dtype=np.int32), x_int]))
    scale = float(tpu * n)
    int_obj_scaled = int_obj / scale
    lb_obj_scaled = lb_obj / scale

    # 6. Write exact required output JSON (only the 4 required fields)
    output_obj = {
        "problem_id": inst["problem_id"],
        "instance_id": inst["instance_id"],
        "instance_sha256": instance_sha256,
        "decisions": decisions,
    }
    out_dir = os.path.dirname(os.path.abspath(output_path))
    if out_dir and not os.path.exists(out_dir):
        os.makedirs(out_dir, exist_ok=True)
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(output_obj, f, separators=(",", ":"))

    total_time = time.monotonic() - t_start
    ens_desc = [
        (
            round(w, 3),
            (
                f"PARAM:{p[0]}"
                if k == "PARAM"
                else (
                    f"NP:{p[0]}:{'H' if p[13] else 'R'}"
                    if k == "NONPARAM"
                    else k
                )
            ),
        )
        for w, k, p in cv_info["selected_models"]
    ]
    print(
        f"[P0535] done in {total_time:.2f}s | solver={solver_used} "
        f"(kkt_exact={certified}) | "
        f"cv_base={cv_info['baseline_cv_score']/tpu:.5f} -> "
        f"cv_single={cv_info['best_single_score']/tpu:.5f} -> "
        f"cv_ens={cv_info['ens_score']/tpu:.5f} "
        f"(evals={cv_info['cv_evals']}, sigma_ens={cv_info['sigma_ens']:.2f}, ens={ens_desc}) | "
        f"model_lb={lb_obj_scaled:.6f} model_int={int_obj_scaled:.6f} "
        f"gap={(int_obj_scaled - lb_obj_scaled):.2e} | "
        f"mean_order={float(np.mean(x_int)):.2f} | verified=PASS"
    )


if __name__ == "__main__":
    main()
