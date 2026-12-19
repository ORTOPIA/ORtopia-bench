#!/usr/bin/env python3
"""P0478 · 铁路构件的长期养护规划与作业安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, H, P, S = (7, 4, 5, 5) if smoke else (96, 12, 13, 16) if medium else (2800, 15, 16, 28)
    chainage = 48 if smoke else 96
    radius=int(rng.integers(2,5))
    d = dict(
        components=n,
        control=H,
        prediction=P,
        scenarios=S,
        failures=1 if smoke else 3,
        max_renewals=2,
        spacing=3,
        upper_km=chainage,
        physical_units_per_component=2*radius+1,
        rolling_steps=3,
        cluster_length_min=1,
        cluster_length_max=chainage,
        max_clusters=3,
        slot_setup=2,
        minimum_slot=3,
        slot_setup_fee=4,
        slot_breaks=[0, int(rng.integers(1,3)*chainage), 8*chainage+32],
        slot_prices=rng.permutation([1,7]).tolist(),
        available_slots=2,epsilon=1,slot_fee_multiplier=1,unused_cluster_bonus=.125,
        feedback_mu=1/(300*chainage),prediction_probability=[1/S]*S,eta=(S-(1 if smoke else 3))/S,
        sample_period=1,time_min=0,time_max=H+6,
        time_map="Round continuous instants to nearest period. Ignore outside control horizon. Two instants per component including padded future times.",
        aggregation="Mean condition over units. Absolute degradation with reference zero. Equal scenario masses. Only physically covered units get renewed.",
        slot_estimate_rule="Initial estimate equals 1.45 times selected span plus a small positive adjustment. Repeat per equations (38)-(39).",
        physical_time_per_km_on=3,
        physical_time_per_km_off=1,
        cluster_switch=2,
        model_scope="论文联合场景 TIO-MPC 的三个滚动决策时点，条件求解封锁时间窗及维修段范围",
        paper_difference="每个滚动时点保留完整多期干预、联合机会约束、两段时段价格与最多三段轨道维修选择。使用有限代表性联合退化轨迹，结果针对输入的这些轨迹。逐轮循环使用工时与零件预算，滚动更新状态与维修间隔，不把后续尚未取得的量测作为当前决策信息。",
    )
    centers = rng.integers(radius, chainage-radius+1, n)
    pos = centers[:,None]+np.arange(-radius,radius+1)
    cond = rng.integers(9, 16, n)
    # Symmetric offsets preserve component means.
    offset=rng.integers(1,5,(n,radius))
    weights=np.column_stack((cond[:,None]-offset,cond,cond[:,None]+offset[:,::-1]))
    rates = rng.uniform(0.7, 2.0, n)
    season = rng.uniform(0.45, 1.48, (S, P))
    inc = (1 + rng.binomial(3,np.clip(rates[:,None,None]*season[None,:,:]/3,.2,.94))).astype(np.int16)
    renewed = rng.integers(1, 5, (n, S, P), dtype=np.int16)
    limit = (cond + rng.integers(4*((H+1)//2-1), 4*((H+1)//2-1)+9, n)).astype(int)
    if smoke:
        limit = (cond + rng.integers(8, 13, n)).astype(int)
    # Joint working time and parts budgets apply to all selected components.
    labor = rng.integers(2, 6, n)
    parts = rng.integers(2, 8, n)
    cost = rng.integers(11, 66, n)
    cap = np.maximum(5, np.ceil(labor.sum() / H * rng.uniform(1.40, 1.75, H))).astype(int)
    budget = np.maximum(7, np.ceil(parts.sum() / H * rng.uniform(1.35, 1.78, H))).astype(int)
    period=max(d["spacing"],(H+1)//2)
    cap=np.maximum(cap,np.ceil(1.23*labor.sum()/period+labor.max()).astype(int))
    budget=np.maximum(budget,np.ceil(1.23*parts.sum()/period+parts.max()).astype(int))
    for resources in (cap,budget):
        slack=max(1,int(.12*resources.min()))
        resources+=rng.integers(0,slack+1,H)
        if np.ptp(resources)==0:resources[rng.integers(H)]+=1
    return d, dict(
        physical_positions=pos.astype(np.int16),
        unit_severity=weights.astype(np.int16),
        increments=inc,
        renewed=renewed,
        condition_limit=limit,
        labor=labor,
        parts=parts,
        renewal_cost=cost,
        working_time=cap,
        parts_budget=budget,
    )


def generate_oracle(rng,d,a):
    n,S,P=a['increments'].shape
    rates=np.maximum(.1,a['increments'].mean((1,2))-1.)
    return dict(observed_increment=(1+rng.binomial(3,np.clip(rates[:,None]/3,.2,.94),(n,2))).astype('i2'),
                observed_renewal=rng.integers(1,5,(n,2),dtype='i2'),
                future_increment=(1+rng.binomial(3,np.clip(rates[:,None,None]/3,.2,.94),(n,S,2))).astype('i2'),
                future_renewal=rng.integers(1,5,(n,S,2),dtype='i2'))


def advance_units(d,a,t,severity,treated,oracle):
    """Apply realized treatment only, then update the measured state."""
    if not 0<=t<d["rolling_steps"]-1:raise IndexError(t)
    if severity.shape!=a["unit_severity"].shape or treated.shape!=severity.shape:
        raise ValueError("Each physical unit needs a state and treatment flag")
    new=np.where(treated,oracle["observed_renewal"][:,t,None],
                 severity+oracle["observed_increment"][:,t,None])
    return new,new.mean(1)

def advance(d,a,t,condition,action,oracle):
    """Component-only compatibility helper for complete renewals. Use advance_units with the low-level coverage map."""
    if not 0<=t<d["rolling_steps"]-1:
        raise IndexError(t)
    x=np.where(action,oracle["observed_renewal"][:,t],condition+oracle["observed_increment"][:,t])
    inc=np.concatenate((a["increments"][:,:,t+1:],oracle["future_increment"][:,:,:t+1]),axis=2)
    renewed=np.concatenate((a["renewed"][:,:,t+1:],oracle["future_renewal"][:,:,:t+1]),axis=2)
    return x,inc,renewed


def evaluate(d, a, actions):
    n, S, P = a["increments"].shape
    H = d["control"]
    x = a["unit_severity"].mean(axis=1).astype(np.int64)[:, None]
    cost = 0
    bad = np.zeros((n, S), bool)
    path = []
    for t in range(P):
        z = actions[:, t, None] if t < H else np.zeros((n, 1), bool)
        x = np.where(z, a["renewed"][:, :, t], x + a["increments"][:, :, t])
        bad |= x > a["condition_limit"][:, None]
        cost += int(x.sum())
        path.append(x)
    total = cost + S * int(np.sum(a["renewal_cost"][:, None] * actions))
    return total, bad, np.stack(path, axis=2)


def structure(d, a):
    n, S, P = a["increments"].shape
    H = d["control"]
    zero = np.zeros((n, H), dtype=int)
    _, bad, _ = evaluate(d, a, zero)
    dates = np.argmax(
        (a["unit_severity"].mean(axis=1)[:, None, None] + a["increments"].cumsum(axis=2))
        > a["condition_limit"][:, None, None],
        axis=2,
    )
    return dict(
        multiple_intervention_dates=H >= 4 and d["max_renewals"] >= 2,
        varying_resources=bool(np.ptp(a["working_time"])>0 and np.ptp(a["parts_budget"])>0),
        multiple_crew_and_parts_limits=bool(
            min(a["working_time"]) < a["labor"].sum() and min(a["parts_budget"]) < a["parts"].sum()
        ),
        joint_risk_active_without_intervention=bool(bad.any(axis=0).sum() > d["failures"]),
        heterogeneous_condition_deadlines=bool(np.unique(dates[bad]).size > 1),
        random_scenario_paths=bool(np.ptp(a["increments"], axis=1).max() > 1),
        finite_joint_scenarios_all_different=len(
            np.unique(a["increments"].transpose(1, 0, 2).reshape(S, -1), axis=0)
        )
        == S,
        renewal_depends_on_observed_mode=bool(np.ptp(a["renewed"], axis=1).max() > 0),
        distinct_severity_and_unit_positions=bool(
            np.ptp(a["unit_severity"]) > 1 and np.ptp(a["physical_positions"]) > 2
        ),
    )


PROBLEM = "P0478"
EXTENSION = False
SCOPE = "论文联合场景 TIO-MPC 的三个滚动决策时点，条件求解封锁时间窗及维修段范围"
DIFFERENCE = ""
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
