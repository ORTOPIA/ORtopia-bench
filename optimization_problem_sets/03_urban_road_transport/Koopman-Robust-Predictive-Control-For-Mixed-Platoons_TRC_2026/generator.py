#!/usr/bin/env python3
"""P0480 · 混合车队的单时域区间预测控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def calibrate(r, K):
    """Collect distinct nonlinear training and held-out measured trajectories."""
    # Simultaneous independent offline sessions. The larger integer
    # profile index now addresses one session per platoon.
    steps=72
    sig=r.integers(-16,17,(K,steps,3),dtype='i4')
    record=sig*1024
    x=np.empty((K,steps+1,2),dtype='i4')
    x[:,0]=r.integers(-120,121,(K,2))
    local=r.uniform(-3,3,K)
    for h in range(steps):
        a,b=x[:,h].T
        g=np.maximum(0,a+b//2)
        f,u=sig[:,h,:2].T
        x[:,h+1,0]=np.rint(.48*a+.19*b+.015*g+3.8*f+2.1*u)
        x[:,h+1,1]=np.rint(-.13*a+(.39+local/64)*b+.011*g+4.8*f-.8*u)
        old=np.maximum(0,a+b/2)
        new=np.maximum(0,x[:,h+1,0]+x[:,h+1,1]/2)
        record[:,h,2]=np.rint(32*(new-.375*old))+sig[:,h,2]
    return x,record


def _draw(r, smoke, medium=False):
    v, t, K = (2, 2, 2) if smoke else (96, 12, 4) if medium else (32768, 32, 8)
    K=v
    obs, inputs = calibrate(r, K)
    profile = r.permutation(v).astype("i4")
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
    # Check every fit without holding millions of lag matrices.
    ks=[]
    for M,D,C,E,sig in identify(d,a):
        ks.append(dict(D=D,sig=sig,d=np.abs((D[:,:3] @ M[:,:3])*sig).sum()))
    return dict(
        offline_six_dimensional_excitation=all(np.linalg.matrix_rank(k["D"]) == 6 for k in ks),
        nonzero_calibration_radii=all(np.all(k["sig"] > 0) for k in ks),
        uncertainty_depends_on_control=all(np.max(abs(k["D"][:, 3])) > 0 for k in ks),
        nonzero_propagation_after_one_step=all(np.min(k["d"]) > 0 for k in ks),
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
