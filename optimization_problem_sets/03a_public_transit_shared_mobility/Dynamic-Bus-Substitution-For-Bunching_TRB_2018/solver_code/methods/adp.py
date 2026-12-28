"""Two-service ADP dispatch for the four-hour scaled bus experiments.

The training recursion and RNG are the archived, hash-bound implementation of
Algorithm 1. Only the evaluation of its three one-stage candidate actions is
specialized to two in-service buses and one standby. audit_actions compares
that specialization with the original implementation and its matching check.
"""
import hashlib
import importlib.util
import json
import math
from functools import lru_cache
from pathlib import Path
from types import FunctionType

import numpy as np
try:
    from numba import njit
except ModuleNotFoundError as exc:
    if exc.name != "numba":
        raise

    def njit(func):
        """Use the identical Python kernel if the optional JIT is unavailable."""
        return func


SOURCE = Path(__file__).with_name("primary.py")
SOURCE_HASH = "e7c0cc09235297f527628df79e907c51e5ba8aaE450d68421b58df4d9de290d8".lower()
TRAIN_SEED = 1407319
FORECAST_SEED = 2641793


@lru_cache(maxsize=1)
def source():
    if hashlib.sha256(SOURCE.read_bytes()).hexdigest() != SOURCE_HASH:
        raise ValueError("The archived ADP source changed")
    spec = importlib.util.spec_from_file_location("reference_bus_adp", SOURCE)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def parameters(config):
    if (config["N"], config["M"], config["epochs"], config["Delta"], config["step_seconds"]) != (2, 1, 60, 24, 10):
        raise ValueError("Expected the scaled two-service four-hour physical parameters")
    p = dict(config)
    p["experiment"] = source()._config(TRAIN_SEED)
    p["experiment"]["epochs"] = config["epochs"]
    p["derived"] = dict(config["derived"])
    p["derived"]["disturbance_law"] = {"mean": 0.0, "variance": config["sigma"] ** 2}
    return p


def numeric(p):
    return np.array([p["L"], p["E"], p["lambda"], p["B"], p["A"], p["mu"], p["c_M"], p["derived"]["V"]], dtype=float)


@njit
def ordered(a, b, oa, ob, length):
    if a >= b and a - b <= length:
        return a, b, oa, ob
    if b > a and b - a <= length:
        return b, a, ob, oa
    # Preserve total winding on the circle when services cross a full lap.
    ra, rb = a % length, b % length
    winding = math.floor(a / length) + math.floor(b / length)
    turns, high = winding // 2, winding % 2
    put_a_first = (ra >= rb) != (high == 1)
    if put_a_first:
        return (turns + high) * length + ra, turns * length + rb, oa, ob
    return (turns + high) * length + rb, turns * length + ra, ob, oa


@njit
def retire_cost(v, deviation, load):
    length, cruise, _, _, alighting, mu, agency, speed = v
    half = length / 2.0
    duration = half / cruise + alighting * load
    remaining = half
    density = load / half**2
    cost = agency * duration
    for j in range(math.ceil(duration)):
        weight = min(duration - j, 1.0)
        retiring_speed = 1.0 / (1.0 / cruise + max(alighting * density * (2.0 * remaining - 1.0), 0.0))
        move = min(remaining, retiring_speed) if load > 0.0 else 0.0
        alight = density * move * (2.0 * remaining - move)
        delay = max((deviation + j * speed - (half - remaining)) / speed, 0.0)
        cost += mu * weight * delay * alight
        remaining -= move
    return cost


@njit
def scores(v, tick, y, o, tau, pos, shocks, early, late, avail):
    length, cruise, arrivals, boarding, _, mu, agency, speed = v
    steps, draws, _ = shocks.shape
    half = length / 2.0
    target1 = (tick + steps) * speed
    target0 = target1 + half
    action = np.empty(len(y), dtype=np.int64)
    best = np.empty(len(y))
    for i in range(len(y)):
        options = np.zeros(3)
        common = 0.0
        for draw in range(draws):
            a, b = y[i, 0], y[i, 1]
            oa, ob = o[i, 0], o[i, 1]
            for j in range(steps):
                target = (tick + j) * speed
                ga, gb = (b - a) % length, (a - b) % length
                va, vb = cruise * (1.0 - arrivals*boarding*ga), cruise * (1.0 - arrivals*boarding*gb)
                fa, fb = va / half * (2.0 - va/half), vb / half * (2.0 - vb/half)
                common += 0.5*mu*arrivals*(ga*ga/va+gb*gb/vb)
                common += mu*(max((target+half-a)/speed,0.)*oa*fa + max((target-b)/speed,0.)*ob*fb)
                a, b, oa, ob = ordered(a+va+shocks[j,draw,0], b+vb+shocks[j,draw,1],
                                       max(oa*(1-fa),0.)+arrivals*ga,max(ob*(1-fb),0.)+arrivals*gb,length)
            for k in range(3):
                if k and tau[i] != 0.0:
                    continue
                na, nb = a, b
                if k==1:
                    na = target0
                    options[k] += retire_cost(v, target0-a, oa)
                elif k==2:
                    nb = target1
                    options[k] += retire_cost(v, target1-b, ob)
                na, nb, _, _ = ordered(na,nb,0.0,0.0,length)
                da, db = target0-na, target1-nb
                options[k] += da*(early[0] if da<0.0 else late[0]) + db*(early[1] if db<0.0 else late[1])
        options /= draws
        if tau[i] <= steps:
            options[0] += avail
        for k in range(1,3):
            target = target0 if k==1 else target1
            dist = (pos[i] - target) % length
            dist = min(dist, length-dist)
            if tau[i]!=0.0 or dist>cruise*steps:
                options[k] = math.inf
            else:
                options[k] += dist * agency / cruise
        selected = np.argmin(options)
        action[i] = selected-1
        best[i] = options[selected] + common/draws
    return action, best


def slopes(fitted):
    return np.array(fitted["early"]),np.array(fitted["late"]),float(fitted["availability"][0])


def training_plan(p,g,menu,coeff,tick,y,o,tau,pos,bank,check=False):
    ref = source()
    actions, values = scores(numeric(p),tick,ref._metres(y),o,tau[:,0],ref._metres(pos)[:,0],
                             ref._metres(bank),coeff[0],coeff[1],coeff[2][0])
    return actions[:,None], values


def training_signature(p):
    # The source trains on its own exploration distribution, independent of the
    # case's observed initial offset. Identical physical training laws have the same fit.
    return json.dumps([numeric(p).tolist(), p["sigma"], p["Delta"], p["derived"]["O_eq"],p["derived"]["S"],
                       p["experiment"]],sort_keys=True)


_fits = {}


def fit_policy(config):
    p = parameters(config)
    sig = training_signature(p)
    if sig not in _fits:
        ref = source()
        train = FunctionType(ref._fit.__code__, {**ref.__dict__, "_plan": training_plan},
                             "fit_two_service_policy", ref._fit.__defaults__)
        f = train(p)
        online_bank = planning_bank(p)
        f.update(train_seed=TRAIN_SEED,forecast_seed=FORECAST_SEED,
                 training_paths=50,training_epochs=60,forecasts=4,
                 perturb_spacing_fraction=p["experiment"]["perturb"],
                 initial_spread_spacing_fraction=p["experiment"]["spread"],
                 slope_initialization_fractions=[p["experiment"]["early_fraction"],p["experiment"]["late_fraction"]],
                 method="Source Algorithm 1 fitted early/late deviation and standby-availability slopes; Eq.(33) enumerates no action or substituting one of two services.",
                 seeds_scope="Source counter streams 0,1,2 for exploration, training dynamics and forecast. Online counter stream 3 has a different seed and uses the same four private planning draws each decision. Held-out innovations never enter the controller.",
                 physical_training_sha256=hashlib.sha256(sig.encode()).hexdigest(),
                 planning_bank_sha256=hashlib.sha256(online_bank.astype("<f8").tobytes()).hexdigest(),
                 reference_implementation_sha256=SOURCE_HASH)
        _fits[sig] = f
    return json.loads(json.dumps(_fits[sig],allow_nan=False))


def planning_bank(p):
    q = dict(p,experiment=dict(p["experiment"],seed=FORECAST_SEED))
    ref = source()
    return ref._metres(ref._noise(q,3,0,p["experiment"]["forecasts"]))


def make_policy(config, fitted):
    p = parameters(config)
    signature = hashlib.sha256(training_signature(p).encode()).hexdigest()
    if fitted["physical_training_sha256"] != signature:
        raise ValueError("Fitted policy belongs to another physical model")
    v = numeric(p)
    bank = planning_bank(p)
    if hashlib.sha256(bank.astype("<f8").tobytes()).hexdigest() != fitted["planning_bank_sha256"]:
        raise ValueError("Frozen forecast bank changed")
    early,late,avail = slopes(fitted)
    def dispatch(state):
        choices,_ = scores(v,int(state["tick"]),np.asarray(state["position"],dtype=float),
                           np.asarray(state["occupancy"],dtype=float),np.asarray(state["standby_residual"],dtype=float),
                           np.asarray(state["standby_position"],dtype=float),bank,early,late,avail)
        return choices
    return dispatch


def audit_actions(config, fitted, snapshots):
    """Re-evaluate actual observations using the original dyadic geometry and matching oracle."""
    p = parameters(config)
    ref = source()
    geom = ref._geom(p)
    menu = ref._menu(2,1)
    bank = ref._units(planning_bank(p))
    coeff = [np.array(fitted[k],dtype=float) for k in ref.SLOPES]
    checked = 0
    for s,actions in snapshots:
        out,_ = ref._plan(p,geom,menu,coeff,int(s["tick"]),ref._units(s["position"]),
                          np.array(s["occupancy"],dtype=float),np.asarray(s["standby_residual"],dtype=float).reshape(-1,1),
                          ref._units(s["standby_position"]).reshape(-1,1),bank,True)
        if not np.array_equal(out[:,0],np.asarray(actions).reshape(-1)):
            raise ValueError("Accelerated dispatch differs from the independent source action")
        checked += len(out)
    return checked
