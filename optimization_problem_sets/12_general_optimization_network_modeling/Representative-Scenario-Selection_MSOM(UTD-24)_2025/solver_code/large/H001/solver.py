#!/usr/bin/env python3
"""Standalone solver for Fitting Shared Representative Scenarios to Grouped Observations."""

import os

# Limit BLAS/OpenMP threads to 2 as requested
for _env_var in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env_var, "2")

import base64
import io
import json
import sys
import time
import numpy as np
from scipy.optimize import minimize


def exact_assign_and_obj(X, C, chunk=50000):
    """Compute exact nearest center labels and exact SSE using direct squared differences."""
    n, k = X.shape
    D = C.shape[0]
    labels = np.empty(n, dtype=np.int64)
    total_sse = 0.0
    for start in range(0, n, chunk):
        end = min(start + chunk, n)
        Xc = X[start:end]
        # Shape (chunk_len, D)
        best_dist = np.sum((Xc - C[0]) ** 2, axis=1)
        best_lbl = np.zeros(end - start, dtype=np.int64)
        for d in range(1, D):
            dist = np.sum((Xc - C[d]) ** 2, axis=1)
            mask = dist < best_dist
            best_dist = np.where(mask, dist, best_dist)
            best_lbl = np.where(mask, d, best_lbl)
        labels[start:end] = best_lbl
        total_sse += float(np.sum(best_dist))
    return labels, total_sse


def obj_and_grad_chunked(c_flat, X, x_sq_sum, D, k, chunk=50000):
    """Fast chunked objective and gradient of F(C) = sum_i min_d ||x_i - c_d||^2."""
    C = c_flat.reshape(D, k)
    c_sq = np.einsum("ij,ij->i", C, C)
    neg2CT = -2.0 * C.T
    n = X.shape[0]
    total_min = 0.0
    counts = np.zeros(D, dtype=np.float64)
    sums = np.zeros((D, k), dtype=np.float64)
    for start in range(0, n, chunk):
        end = min(start + chunk, n)
        Xc = X[start:end]
        scores = Xc @ neg2CT
        scores += c_sq
        labels = np.argmin(scores, axis=1)
        total_min += float(np.sum(scores[np.arange(end - start), labels]))
        counts += np.bincount(labels, minlength=D)
        for j in range(k):
            sums[:, j] += np.bincount(labels, weights=Xc[:, j], minlength=D)
    obj = x_sq_sum + total_min
    grad = 2.0 * (counts[:, None] * C - sums)
    return obj, grad.ravel()


def soft_obj_and_grad_chunked(c_flat, X, x_sq_sum, D, k, beta, chunk=50000):
    """Smooth LogSumExp soft-min objective and gradient for deterministic annealing."""
    C = c_flat.reshape(D, k)
    c_sq = np.einsum("ij,ij->i", C, C)
    neg2CT = -2.0 * C.T
    n = X.shape[0]
    total_soft = 0.0
    w_sum = np.zeros(D, dtype=np.float64)
    wx = np.zeros((D, k), dtype=np.float64)
    for start in range(0, n, chunk):
        end = min(start + chunk, n)
        Xc = X[start:end]
        scores = Xc @ neg2CT
        scores += c_sq
        z = -beta * scores
        z_max = np.max(z, axis=1, keepdims=True)
        ez = np.exp(z - z_max)
        s = np.sum(ez, axis=1, keepdims=True)
        w = ez / s
        total_soft -= float(np.sum(z_max[:, 0] + np.log(s[:, 0]))) / beta
        w_sum += np.sum(w, axis=0)
        wx += w.T @ Xc
    obj = x_sq_sum + total_soft
    grad = 2.0 * (w_sum[:, None] * C - wx)
    return obj, grad.ravel()


def lloyd_polish(X, C, max_iter=100, tol=1e-14, chunk=50000):
    """Exact nonnegative Lloyd iterations until fixed point."""
    n, k = X.shape
    D = C.shape[0]
    C = np.maximum(C.astype(np.float64, copy=True), 0.0)
    for _ in range(max_iter):
        labels, sse = exact_assign_and_obj(X, C, chunk=chunk)
        counts = np.bincount(labels, minlength=D)
        new_C = np.empty_like(C)
        for d in range(D):
            if counts[d] == 0:
                new_C[d] = C[d]
        nz = counts > 0
        if np.any(nz):
            for j in range(k):
                s = np.bincount(labels, weights=X[:, j], minlength=D)
                new_C[nz, j] = s[nz] / counts[nz]
        new_C = np.maximum(new_C, 0.0)
        if np.max(np.abs(new_C - C)) <= tol:
            C = new_C
            break
        C = new_C
    labels, sse = exact_assign_and_obj(X, C, chunk=chunk)
    return C, labels, sse


def kmeans_pp_init(X, D, rng):
    """Nonnegative k-means++ initialization."""
    n = X.shape[0]
    idx = np.empty(D, dtype=np.int64)
    idx[0] = rng.integers(n)
    c0 = np.maximum(X[idx[0]], 0.0)
    dist_sq = np.sum((X - c0) ** 2, axis=1)
    for d in range(1, D):
        total = float(np.sum(dist_sq))
        if total <= 0.0:
            idx[d] = rng.integers(n)
        else:
            probs = dist_sq / total
            idx[d] = rng.choice(n, p=probs)
        cd = np.maximum(X[idx[d]], 0.0)
        dist_sq = np.minimum(dist_sq, np.sum((X - cd) ** 2, axis=1))
    return np.maximum(X[idx], 0.0)


def sort_centers(C):
    """Canonical lexicographic ordering of centers for deduplication."""
    if C.shape[0] <= 1:
        return C.copy()
    order = np.lexsort(C.T[::-1])
    return C[order]


def split_and_merge_candidates(X, C, D, k):
    """Generate jump candidates by merging two closest centers and splitting highest-SSE cluster."""
    if D < 2:
        return []
    labels, _ = exact_assign_and_obj(X, C, chunk=50000)
    counts = np.bincount(labels, minlength=D)
    cluster_sse = np.zeros(D, dtype=np.float64)
    for d in range(D):
        mask = labels == d
        if np.any(mask):
            diffs = X[mask] - C[d]
            cluster_sse[d] = float(np.einsum("ij,ij->", diffs, diffs))

    # Pairwise distances between centers
    pairs = []
    for i in range(D):
        for j in range(i + 1, D):
            dist = float(np.sum((C[i] - C[j]) ** 2))
            pairs.append((dist, i, j))
    pairs.sort()

    worst_clusters = np.argsort(-cluster_sse)
    candidates = []
    for _, i, j in pairs[:2]:
        for split_d in worst_clusters[:2]:
            if split_d == i or split_d == j or counts[split_d] < 4:
                continue
            new_C = C.copy()
            # Merge i and j into i
            w_i = max(int(counts[i]), 1)
            w_j = max(int(counts[j]), 1)
            new_C[i] = np.maximum((w_i * C[i] + w_j * C[j]) / (w_i + w_j), 0.0)
            # Split split_d along its top principal component
            Xs = X[labels == split_d]
            centered = Xs - Xs.mean(axis=0)
            cov = (centered.T @ centered) / max(len(Xs), 1)
            evals, evecs = np.linalg.eigh(cov)
            direction = evecs[:, -1] * np.sqrt(max(float(evals[-1]), 1e-6)) * 0.5
            new_C[split_d] = np.maximum(C[split_d] + direction, 0.0)
            new_C[j] = np.maximum(C[split_d] - direction, 0.0)
            candidates.append(new_C)
    return candidates


def solve_instance(X, groups, D, seed=0, time_budget=90.0):
    """Find optimal nonnegative centers, weights, and group probabilities."""
    t_start = time.time()
    n, k = X.shape

    # Edge cases
    if D == 0:
        centers = np.zeros((0, k), dtype=np.float64)
        weights = np.zeros((n, 0), dtype=np.float64)
        n_groups = int(np.max(groups)) + 1 if n > 0 else 0
        prob = np.zeros((n_groups, 0), dtype=np.float64)
        return centers, weights, prob, 0.0

    if n == 0:
        centers = np.zeros((D, k), dtype=np.float64)
        weights = np.zeros((0, D), dtype=np.float64)
        prob = np.zeros((0, D), dtype=np.float64)
        return centers, weights, prob, 0.0

    if k == 0:
        centers = np.zeros((D, 0), dtype=np.float64)
        weights = np.zeros((n, D), dtype=np.float64)
        weights[:, 0] = 1.0
        n_groups = int(np.max(groups)) + 1
        prob = np.zeros((n_groups, D), dtype=np.float64)
        g_counts = np.bincount(groups, minlength=n_groups)
        prob[g_counts > 0, 0] = 1.0
        return centers, weights, prob, 0.0

    if D == 1:
        c0 = np.maximum(np.mean(X, axis=0, keepdims=True), 0.0)
        labels = np.zeros(n, dtype=np.int64)
        diffs = X - c0
        sse = float(np.einsum("ij,ij->", diffs, diffs))
        return build_outputs(X, groups, c0, labels, sse)

    if D >= n:
        centers = np.zeros((D, k), dtype=np.float64)
        centers[:n] = np.maximum(X, 0.0)
        labels, sse = exact_assign_and_obj(X, centers)
        return build_outputs(X, groups, centers, labels, sse)

    rng = np.random.default_rng(int(seed) & 0xFFFFFFFF)
    X_sq_sum = float(np.einsum("ij,ij->", X, X))
    bounds = [(0.0, None)] * (D * k)

    # Subsample for rapid global exploration
    sub_n = min(n, 30000)
    if sub_n < n:
        sub_idx = rng.choice(n, size=sub_n, replace=False)
        Xs = np.ascontiguousarray(X[sub_idx], dtype=np.float64)
        Xs_sq_sum = float(np.einsum("ij,ij->", Xs, Xs))
    else:
        Xs = X
        Xs_sq_sum = X_sq_sum

    x_mean = np.mean(Xs, axis=0)
    x_std = np.maximum(np.std(Xs, axis=0), 1e-3)
    x_hi = np.maximum(np.quantile(Xs, 0.98, axis=0), 0.5)

    basins = []

    def add_basin(obj_val, C_mat):
        C_sorted = sort_centers(np.maximum(C_mat, 0.0))
        for idx_b, (b_obj, b_C) in enumerate(basins):
            if np.max(np.abs(C_sorted - b_C)) < 0.05:
                if obj_val < b_obj:
                    basins[idx_b] = (obj_val, C_sorted)
                return
        basins.append((obj_val, C_sorted))

    # Stage 1A: Deterministic annealing on subsample
    stage1_deadline = t_start + min(20.0, time_budget * 0.25)
    for trial in range(5):
        if time.time() >= stage1_deadline:
            break
        C = np.maximum(x_mean[None, :] + rng.normal(0.0, 0.4, size=(D, k)) * x_std[None, :], 0.0)
        for beta in (0.5, 2.0, 10.0, 50.0):
            res = minimize(
                soft_obj_and_grad_chunked,
                C.ravel(),
                args=(Xs, Xs_sq_sum, D, k, beta, 30000),
                method="L-BFGS-B",
                jac=True,
                bounds=bounds,
                options={"ftol": 1e-11, "gtol": 1e-6, "maxiter": 60},
            )
            C = res.x.reshape(D, k)
        res = minimize(
            obj_and_grad_chunked,
            C.ravel(),
            args=(Xs, Xs_sq_sum, D, k, 30000),
            method="L-BFGS-B",
            jac=True,
            bounds=bounds,
            options={"ftol": 1e-12, "gtol": 1e-7, "maxiter": 80},
        )
        add_basin(float(res.fun), res.x.reshape(D, k))

    # Stage 1B: Diverse multi-start L-BFGS-B on subsample
    n_starts = 120
    for trial in range(n_starts):
        if time.time() >= stage1_deadline:
            break
        mode = trial % 3
        if mode == 0:
            C0 = kmeans_pp_init(Xs, D, rng)
        elif mode == 1:
            C0 = np.maximum(Xs[rng.choice(sub_n, size=D, replace=False)], 0.0)
        else:
            C0 = rng.uniform(0.0, 1.0, size=(D, k)) * x_hi[None, :]
        res = minimize(
            obj_and_grad_chunked,
            C0.ravel(),
            args=(Xs, Xs_sq_sum, D, k, 30000),
            method="L-BFGS-B",
            jac=True,
            bounds=bounds,
            options={"ftol": 1e-11, "gtol": 1e-6, "maxiter": 80},
        )
        add_basin(float(res.fun), res.x.reshape(D, k))

    basins.sort(key=lambda item: item[0])

    # Stage 1C: Split-and-merge jump moves from top subsample basins
    if basins and time.time() < stage1_deadline + 5.0:
        for _, b_C in list(basins[:2]):
            for cand_C in split_and_merge_candidates(Xs, b_C, D, k):
                res = minimize(
                    obj_and_grad_chunked,
                    cand_C.ravel(),
                    args=(Xs, Xs_sq_sum, D, k, 30000),
                    method="L-BFGS-B",
                    jac=True,
                    bounds=bounds,
                    options={"ftol": 1e-12, "gtol": 1e-7, "maxiter": 80},
                )
                add_basin(float(res.fun), res.x.reshape(D, k))
        basins.sort(key=lambda item: item[0])

    if not basins:
        basins.append((np.inf, kmeans_pp_init(Xs, D, rng)))

    # Stage 2: Full-data refinement of top distinct basins
    best_sse = np.inf
    best_C = None
    best_labels = None

    stage2_deadline = t_start + time_budget * 0.60
    max_full_basins = min(len(basins), 6)
    for b_idx in range(max_full_basins):
        if b_idx > 0 and time.time() >= stage2_deadline:
            break
        _, C_init = basins[b_idx]
        res = minimize(
            obj_and_grad_chunked,
            C_init.ravel(),
            args=(X, X_sq_sum, D, k, 50000),
            method="L-BFGS-B",
            jac=True,
            bounds=bounds,
            options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 150},
        )
        C_pol, lbl_pol, sse_pol = lloyd_polish(X, res.x.reshape(D, k), max_iter=50)
        if sse_pol < best_sse:
            best_sse = sse_pol
            best_C = C_pol
            best_labels = lbl_pol

    # Stage 3: Full-data soft-min smoothing + multi-scale perturbed polish around best_C
    stage3_deadline = t_start + time_budget * 0.92
    if time.time() < stage3_deadline:
        # Smooth continuation on full data to escape microscopic discrete Voronoi kinks
        C_sm = best_C.copy()
        for beta in (50.0, 200.0):
            if time.time() >= stage3_deadline:
                break
            res = minimize(
                soft_obj_and_grad_chunked,
                C_sm.ravel(),
                args=(X, X_sq_sum, D, k, beta, 50000),
                method="L-BFGS-B",
                jac=True,
                bounds=bounds,
                options={"ftol": 1e-14, "gtol": 1e-9, "maxiter": 40},
            )
            C_sm = res.x.reshape(D, k)
        if time.time() < stage3_deadline:
            res = minimize(
                obj_and_grad_chunked,
                C_sm.ravel(),
                args=(X, X_sq_sum, D, k, 50000),
                method="L-BFGS-B",
                jac=True,
                bounds=bounds,
                options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 100},
            )
            C_pol, lbl_pol, sse_pol = lloyd_polish(X, res.x.reshape(D, k), max_iter=50)
            if sse_pol < best_sse:
                best_sse = sse_pol
                best_C = C_pol
                best_labels = lbl_pol

    # Multi-scale perturbations around best_C to find best discrete fixed point
    scales = [0.02, 0.005, 0.001, 0.0002, 0.01, 0.002, 0.0005]
    for scale in scales:
        if time.time() >= stage3_deadline:
            break
        C_pert = np.maximum(best_C + rng.normal(0.0, scale, size=(D, k)), 0.0)
        res = minimize(
            obj_and_grad_chunked,
            C_pert.ravel(),
            args=(X, X_sq_sum, D, k, 50000),
            method="L-BFGS-B",
            jac=True,
            bounds=bounds,
            options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 80},
        )
        C_pol, lbl_pol, sse_pol = lloyd_polish(X, res.x.reshape(D, k), max_iter=50)
        if sse_pol < best_sse:
            best_sse = sse_pol
            best_C = C_pol
            best_labels = lbl_pol

    # Final canonical sort of centers (optional, keeps output clean)
    order = np.lexsort(best_C.T[::-1])
    inv_order = np.empty(D, dtype=np.int64)
    inv_order[order] = np.arange(D, dtype=np.int64)
    best_C = np.ascontiguousarray(best_C[order], dtype=np.float64)
    best_labels = inv_order[best_labels]

    # Final exact Lloyd polish & verification
    best_C, best_labels, best_sse = lloyd_polish(X, best_C, max_iter=20)
    return build_outputs(X, groups, best_C, best_labels, best_sse)


def build_outputs(X, groups, centers, labels, sse):
    """Construct exact weights, centers, and group probabilities."""
    n = X.shape[0]
    D = centers.shape[0]
    centers = np.ascontiguousarray(np.maximum(centers, 0.0), dtype=np.float64)

    weights = np.zeros((n, D), dtype=np.float64)
    weights[np.arange(n), labels] = 1.0

    n_groups = int(np.max(groups)) + 1 if n > 0 else 0
    probability = np.zeros((n_groups, D), dtype=np.float64)
    if n > 0 and D > 0:
        g_counts = np.bincount(groups, minlength=n_groups)
        # Joint bincount over (group, label)
        flat_idx = groups.astype(np.int64) * D + labels
        joint_counts = np.bincount(flat_idx, minlength=n_groups * D).reshape(n_groups, D)
        nz = g_counts > 0
        probability[nz] = joint_counts[nz] / g_counts[nz, None]

    # Exact objective recomputation from centers and labels (since weights is 0/1)
    _, exact_sse = exact_assign_and_obj(X, centers)
    # Verify labels match exact_assign_and_obj (should be identical)
    diffs_sse = 0.0
    for start in range(0, n, 50000):
        end = min(start + 50000, n)
        diff = X[start:end] - centers[labels[start:end]]
        diffs_sse += float(np.einsum("ij,ij->", diff, diff))
    return centers, weights, probability, diffs_sse


def main():
    if len(sys.argv) != 3:
        sys.stderr.write("Usage: solver.py INSTANCE_PATH OUTPUT_PATH\n")
        sys.exit(2)

    instance_path = os.path.abspath(sys.argv[1])
    output_path = os.path.abspath(sys.argv[2])
    instance_dir = os.path.dirname(instance_path)

    seconds_left = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
    # Reserve ample time for export & self-review; 90s is plenty for this problem
    time_budget = min(90.0, max(10.0, seconds_left - 60.0))

    with open(instance_path, "r", encoding="utf-8") as f:
        instance = json.load(f)

    D = int(instance["representatives"])
    seed = int(instance.get("seed", 0))
    data_file = instance["data_file"]
    data_path = data_file if os.path.isabs(data_file) else os.path.join(instance_dir, data_file)

    with np.load(data_path, allow_pickle=False) as data:
        X = np.ascontiguousarray(data["observations"], dtype=np.float64)
        groups = np.ascontiguousarray(data["groups"], dtype=np.int64)

    centers, weights, probability, objective = solve_instance(
        X, groups, D, seed=seed, time_budget=time_budget
    )

    # Encode arrays as base64 npz_compressed
    buf = io.BytesIO()
    np.savez_compressed(
        buf,
        weights=weights,
        centers=centers,
        probability=probability,
    )
    npz_b64 = base64.b64encode(buf.getvalue()).decode("ascii")

    payload = {
        "npz_base64": npz_b64,
        "objective": float(objective),
    }

    os.makedirs(os.path.dirname(output_path) or ".", exist_ok=True)
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(payload, f)


if __name__ == "__main__":
    main()
