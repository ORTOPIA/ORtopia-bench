#!/usr/bin/env python3
"""P0480 · 混合车队的单时域区间预测控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def calibrate(r, K):
    """Collect distinct nonlinear training and held-out measured trajectories."""
    records = []
    for s in range(K):
        # State deviations are spacing and speed. The fixed offline ReLU encoder
        # adds a nonlinear third observable; all three auxiliary inputs vary.
        sig = r.integers(-16, 17, (64, 3))
        record = sig * 1024
        x = np.empty((65, 2), np.int32)
        x[0] = r.integers(-120, 121, 2)
        local = int(r.integers(-3, 4))
        for h in range(64):
            g = max(0, x[h, 0] + x[h, 1] // 2)
            nx = np.array(
                [
                    0.48 * x[h, 0] + 0.19 * x[h, 1] + 0.015 * g + 3.8 * sig[h, 0] + 2.1 * sig[h, 1],
                    -0.13 * x[h, 0]
                    + (0.39 + local / 64) * x[h, 1]
                    + 0.011 * g
                    + 4.8 * sig[h, 0]
                    - 0.8 * sig[h, 1],
                ]
            )
            x[h + 1] = np.rint(nx).astype(int)
            # The measured ancillary excitation is the innovation of the
            # nonlinear range sensor plus bounded independent quantization;
            # online propagation treats its disturbance as a bounded input.
            old = max(0.0, x[h, 0] + x[h, 1] / 2)
            new = max(0.0, x[h + 1, 0] + x[h + 1, 1] / 2)
            record[h, 2] = round(32 * (new - 0.375 * old)) + sig[h, 2]
        records.append((x, record))
    return np.stack([a for a, _ in records]), np.stack([b for _, b in records])


def _draw(r, smoke, medium=False):
    v, t, K = (2, 2, 2) if smoke else (96, 12, 4) if medium else (32768, 32, 8)
    obs, inputs = calibrate(r, K)
    profile = r.integers(K, size=v, dtype=np.uint8)
    initial = r.integers(-36, 37, (v, 2), dtype=np.int16)
    desire = r.integers(-108, 109, (t, v, 2), dtype=np.int16)
    # Smooth targets retain heterogeneous stop-and-go pressure across cohorts.
    for h in range(1, t):
        desire[h] = ((2 * desire[h - 1].astype(np.int32) + desire[h]) // 3).astype(np.int16)
    d = dict(
        platoons=v,
        periods=t,
        identification_periods=16 if smoke else 40,
        disturbance_radius=1 / 32,
        perturbation_radius=1 / 64,
        projection_error=1 / 4096,
        scope="Koopman 异质车队鲁棒预测控制 (50)，不确定作用于控制和已传播状态，以依控制的可达区间求解",
        paper_difference="把单辆受控车的局部间距—速度跟驰模型扩展到协同车队，相邻受控车执行命令差限制。每辆保留数据辨识、非线性 ReLU 提升、集合传播及(50e)区间内的优化状态。初始提升取单点编码器，状态为运行基准附近的偏差量。离线第三路辅助激励采用测距非线性分量的新息叠加实测量化扰动，在线仍按有界区间传播。投影集合包含正的测量误差。",
    )
    a = dict(
        offline_state256=obs,
        offline_inputs16384=inputs,
        profile=profile,
        initial256=initial,
        reference256=desire,
        lead256=r.integers(-12, 13, v, dtype=np.int16),
        coupling256=r.integers(45, 91, v, dtype=np.int16),
        state_limit256=np.array([165, 160]),
        q=np.array([2, 1]),
        r_control=0.125,
    )
    return d, a


def identify(d, a):
    records = []
    for obs, inp in zip(a["offline_state256"], a["offline_inputs16384"]):
        x = obs.T / 256
        z = np.vstack((x, np.maximum(0, x[0] + x[1] / 2) / 8))
        ctrl = inp.T / 16384
        phi = np.vstack((z[:, :-1], ctrl))
        T = d["identification_periods"]
        D = np.linalg.pinv(phi[:, :T])
        E = np.linalg.pinv(z[:, 1 : T + 1])
        center = z[:, 1 : T + 1] @ D
        proj = np.hstack((np.eye(2), np.zeros((2, 1))))
        # Training measurement x is exactly the first two lifted coordinates,
        # so X+ Z+^dagger is this projection under the full row-rank premise.
        if (
            np.linalg.norm(x[:, 1 : T + 1] @ E - proj, np.inf) > 1e-9
            or np.linalg.matrix_rank(phi[:, :T]) != 6
        ):
            raise ValueError("Invalid offline fit")
        resid = np.abs(z[:, T + 1 :] - center @ phi[:, T:]).max(axis=1)
        sigma = np.ceil(resid * 4096) / 4096
        records.append((center, D, proj, E, sigma))
    return records


def kernels(d, a):
    """Closed-form support radii for every propagated generator, including products."""
    T = d["periods"]
    all_k = []
    for M, D, C, E, sig in identify(d, a):
        A = M[:, :3]
        B = M[:, 3]
        H = M[:, 4]
        J = M[:, 5]
        dr = d["disturbance_radius"]
        pr = d["perturbation_radius"]
        out = d["projection_error"]
        # Each matrix-error generator has just one nonzero output row. Its
        # products with all old generators are collinear on that output axis.
        # At each update retain A^j H, A^j J and A^j diag(sigma) separately.
        DP = D[:, :3]
        hDG = []
        hCG = []
        hEG = []
        baseD = []
        baseC = []
        baseE = []
        power = np.eye(3)
        for lag in range(T):
            mats = (DP @ power, C @ power, E @ power)
            for mm, rr, base in zip(mats, (hDG, hCG, hEG), (baseD, baseC, baseE)):
                vals = np.abs(mm * sig).sum(axis=1)
                const = np.abs(mm @ H) * dr + np.abs(mm @ J) * pr
                rr.append(float(vals.sum()) if rr is not hCG else vals)
                base.append(float(const.sum()) if base is not baseC else const)
            power = power @ A
        all_k.append(
            dict(
                A=A,
                B=B,
                H=H,
                J=J,
                C=C,
                D=D,
                E=E,
                sig=sig,
                d=np.array(hDG),
                c=np.array(hCG),
                e=np.array(hEG),
                bd=np.array(baseD),
                bc=np.array(baseC),
                be=np.array(baseE),
                fixed=1 + np.abs(D[:, 4]).sum() * dr + np.abs(D[:, 5]).sum() * pr,
                output_error=out,
            )
        )
    return all_k


def structure(d, a):
    ks = kernels(d, a)
    return dict(
        offline_six_dimensional_excitation=all(np.linalg.matrix_rank(k["D"]) == 6 for k in ks),
        nonzero_calibration_radii=all(np.all(k["sig"] > 0) for k in ks),
        uncertainty_depends_on_control=all(np.max(abs(k["D"][:, 3])) > 0 for k in ks),
        matrix_times_prior_generators=all(np.min(k["d"]) > 0 for k in ks),
        positive_disturbances_and_projection=min(
            d["disturbance_radius"], d["perturbation_radius"], d["projection_error"]
        )
        > 0,
        connected_acceleration_differences=d["platoons"] > 1
        and bool(np.all((a["coupling256"] > 0) & (a["coupling256"] < 512))),
        heterogeneous_references=bool(np.ptp(a["reference256"]) > 0),
    )


PROBLEM = "P0480"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "把单辆受控车的局部间距—速度跟驰模型扩展到协同车队，相邻受控车执行命令差限制。每辆保留数据辨识、非线性 ReLU 提升、集合传播及(50e)区间内的优化状态。初始提升取单点编码器，状态为运行基准附近的偏差量。离线第三路辅助激励采用测距非线性分量的新息叠加实测量化扰动，在线仍按有界区间传播。投影集合包含正的测量误差。\nKoopman 异质车队鲁棒预测控制 (50)，不确定作用于控制和已传播状态，以依控制的可达区间求解\n将单车局部跟驰扩为协同车队，新增相邻受控车辆的命令差限制；各车仍执行原模型的数据辨识、非线性提升和不确定集合传播。"
RETIRED_OPTIONS = {}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
