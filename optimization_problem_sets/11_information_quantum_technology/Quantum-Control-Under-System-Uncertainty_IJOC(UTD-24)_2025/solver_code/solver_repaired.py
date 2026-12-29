"""P56 selected M1--M5/M8 Euler relaxation, with explicit CVaR-definition repair.

The control domain is [0,1]. Unitarity and a state-entry bound are not constraints
of the selected Euler model. Reported solutions are local feasible solutions,
not global optima. The 3600-second default is a monotonic computation budget.
"""
import argparse
import json
import time
from pathlib import Path
import numpy as np

# The independent feasibility certificate only needs NumPy.
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    threadpool_limits = None
if threadpool_limits is not None:
    _THREAD_LIMIT = threadpool_limits(limits=2)


def matrix(value):
    return np.asarray([[complex(x["real"], x["imag"]) if isinstance(x, dict)
                        else complex(x) for x in row] for row in value])


def encoded(value):
    return {"real": np.real(value).tolist(), "imag": np.imag(value).tolist()}


def independent_certificate(d, result):
    """Rebuild dynamics in real/imaginary parts, independently of optimization."""
    u = np.asarray(result["control"], dtype=float)
    J, T, S = len(d["H^(j)"]), int(d["T"]), len(d["p"])
    dimension = len(d["X_init"])
    if u.shape != (J, T) or not np.isfinite(u).all():
        raise ValueError("Every finite control entry is required")
    if len(result["states"]) != S:
        raise ValueError("Every scenario state history is required")
    for history in result["states"]:
        if len(history) != T + 1:
            raise ValueError("Every initial and time-indexed state is required")
        for state in history:
            for component in ("real", "imag"):
                array = np.asarray(state[component], dtype=float)
                if array.shape != (dimension, dimension) or not np.isfinite(array).all():
                    raise ValueError("Every finite complex state entry is required")
    for key in ("scenario_losses", "risk_excess"):
        array = np.asarray(result[key], dtype=float)
        if array.shape != (S,) or not np.isfinite(array).all():
            raise ValueError("Every finite scenario risk value is required")
    for key in ("risk_threshold", "CVaR", "SOS1_penalty", "objective_value"):
        if not np.isfinite(float(result[key])):
            raise ValueError("Nonfinite certificate scalar: " + key)
    ids = list(d["H^(j)"])
    T, S = int(d["T"]), len(d["p"])
    p = np.asarray(d["p"], dtype=float)
    target, initial = matrix(d["X_targ"]), matrix(d["X_init"])
    H0 = matrix(d["H^(0)"])
    controls = [matrix(d["H^(j)"][j]) for j in ids]
    histories = result["states"]
    losses, residuals, unitarity = [], [], []
    dimension = len(initial)
    residuals.append(float(np.max(np.abs(u - np.clip(u, 0, 1)))))
    for s in range(S):
        real, imag = initial.real.copy(), initial.imag.copy()
        saved = histories[s]
        residuals.append(float(np.max(np.abs(
            real + 1j * imag - (np.asarray(saved[0]["real"]) + 1j * np.asarray(saved[0]["imag"]))))))
        for k in range(T):
            hr = (1 + d["xi_0"][s][k]) * H0.real
            hi = (1 + d["xi_0"][s][k]) * H0.imag
            for j, channel in enumerate(ids):
                weight = (1 + d["xi"][channel][s][k]) * u[j, k]
                hr = hr + weight * controls[j].real
                hi = hi + weight * controls[j].imag
            # (I - i dt (hr+i hi)) (real+i imag)
            next_real = real + d["Delta_t"] * (hi @ real + hr @ imag)
            next_imag = imag + d["Delta_t"] * (hi @ imag - hr @ real)
            real, imag = next_real, next_imag
            recovered = real + 1j * imag
            recorded = np.asarray(saved[k + 1]["real"]) + 1j * np.asarray(saved[k + 1]["imag"])
            residuals.append(float(np.max(np.abs(recovered - recorded))))
            unitarity.append(float(np.max(np.abs(recovered.conj().T @ recovered - np.eye(dimension)))))
        # trace(target^H X) = sum(conj(target_ab) X_ab)
        overlap = sum(np.conj(target[a, b]) * complex(real[a, b], imag[a, b])
                      for a in range(dimension) for b in range(dimension))
        losses.append(float(1 - abs(overlap) / dimension))
    z = float(result["risk_threshold"])
    excess = np.asarray(result["risk_excess"], dtype=float)
    epigraph_violation = max(0.0, float(-excess.min()), float(np.max(np.asarray(losses) - z - excess)))
    # M6R gives lower bounds on the excesses. M7R values the submitted
    # threshold and excesses, even when this feasible risk term is suboptimal.
    cvar = z + float(p @ excess) / d["eta"]
    penalty = sum((sum(float(u[j, k]) for j in range(len(ids))) - 1) ** 2 for k in range(T))
    objective = d["alpha"] * sum(float(p[s]) * losses[s] for s in range(S)) + (
        1 - d["alpha"]) * cvar + d["theta"] * penalty
    checks = residuals + [epigraph_violation,
                         abs(cvar - result["CVaR"]), abs(penalty - result["SOS1_penalty"]),
                         max(abs(losses[s] - result["scenario_losses"][s]) for s in range(S)),
                         abs(objective - result["objective_value"])]
    maximum = max(checks)
    return {"passed": bool(np.isfinite(checks).all() and maximum <= 1e-7),
            "max_residual": maximum,
            "state_and_control_max_residual": max(residuals),
            "CVaR_epigraph_violation": epigraph_violation,
            "objective_recomputed": objective,
            "unitarity_deviation_diagnostic_only": max(unitarity),
            "scope": "M1--M5, M8 Euler continuous model; explicitly repaired finite-scenario CVaR. No unitarity/state-bound constraint invented."}


def solve(d, time_limit=3600):
    if d.get("pulse_grid",{}).get("encoding")=="time-resolved-pauli-v1":
        from pulse_train import pulse_solve
        return pulse_solve(d,time_limit)
    from scipy.optimize import minimize
    time_limit = 3600.0
    started = time.monotonic()
    deadline = started + float(time_limit)
    ids = list(d["H^(j)"])
    J, T = len(ids), int(d["T"])
    p = np.asarray(d["p"], dtype=float)
    S = len(p)
    if not (0 < d["eta"] <= 1 and 0 <= d["alpha"] <= 1 and d["theta"] >= 0
            and d["Delta_t"] > 0 and np.all(p >= 0) and abs(float(p.sum()) - 1) < 1e-10):
        raise ValueError("Invalid finite-scenario probability, risk, or time parameters.")
    H0 = matrix(d["H^(0)"])
    HJ = [matrix(d["H^(j)"][j]) for j in ids]
    X0, target = matrix(d["X_init"]), matrix(d["X_targ"])
    dim = len(X0)
    xi0 = np.asarray(d["xi_0"])
    xi = np.asarray([d["xi"][j] for j in ids])
    best = [float("inf"), None]
    evaluations = 0

    def simulate(flat):
        u = np.asarray(flat).reshape(J, T)
        states, losses = [], []
        for s in range(S):
            X = X0.copy()
            history = [X.copy()]
            for k in range(T):
                H = (1 + xi0[s, k]) * H0
                for j in range(J):
                    H = H + (1 + xi[j, s, k]) * u[j, k] * HJ[j]
                X = (np.eye(dim) - 1j * d["Delta_t"] * H) @ X
                history.append(X.copy())
            losses.append(float(1 - abs(np.trace(target.conj().T @ X)) / dim))
            states.append(history)
        losses = np.asarray(losses)
        values = np.asarray([z + p @ np.maximum(losses - z, 0) / d["eta"] for z in losses])
        risk_idx = int(np.argmin(values))
        z, cv = float(losses[risk_idx]), float(values[risk_idx])
        penalty = float(np.sum((u.sum(axis=0) - 1) ** 2))
        objective = float(d["alpha"] * (p @ losses) + (1 - d["alpha"]) * cv + d["theta"] * penalty)
        return objective, losses, cv, penalty, z, states

    class BudgetExpired(Exception):
        pass

    def evaluate(x):
        nonlocal evaluations
        if time.monotonic() >= deadline:
            raise BudgetExpired
        value = simulate(x)[0]
        evaluations += 1
        if value < best[0]:
            best[:] = [value, np.asarray(x).copy()]
        return value

    rng = np.random.default_rng(int(d["completion_seed"]))
    records, exhausted = [], False
    # Always construct a feasible incumbent before attempting local search.
    initial = np.full(J * T, 1 / J)
    initial_value = simulate(initial)[0]
    best[:] = [initial_value, initial.copy()]
    for k in range(6):
        x0 = initial if k == 0 else rng.uniform(0, 1, J * T)
        try:
            opt = minimize(evaluate, x0, method="L-BFGS-B", bounds=[(0, 1)] * (J * T),
                           options={"maxiter": 500, "ftol": 1e-12, "maxls": 50, "gtol": 1e-7})
            records.append({"start": k, "objective": float(opt.fun), "converged": bool(opt.success),
                            "message": str(opt.message), "iterations": int(opt.nit)})
        except BudgetExpired:
            exhausted = True
            records.append({"start": k, "stopped": "monotonic_time_limit"})
            break
    value, losses, cv, penalty, z, states = simulate(best[1])
    result = {"status": "time_limit_feasible" if exhausted else "feasible_local_solution",
              "objective_value": value, "best_bound": None, "gap": None,
              "control": best[1].reshape(J, T).tolist(),
              "scenario_losses": losses.tolist(), "risk_threshold": z,
              "risk_excess": np.maximum(losses - z, 0).tolist(),
              "CVaR": cv, "SOS1_penalty": penalty,
              "states": [[encoded(x) for x in scenario] for scenario in states],
              "multistart_history": records, "evaluations": evaluations,
              "time_limit_seconds": float(time_limit), "threads": 2,
              "global_optimality_proved": False,
              "runtime": time.monotonic() - started}
    result["validation"] = independent_certificate(d, result)
    if not result["validation"]["passed"]:
        raise ValueError("Full Euler model certificate failed: " + str(result["validation"]))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--time-limit", type=float, default=3600)
    args = parser.parse_args()
    answer = solve(json.loads(Path(args.instance).read_text(encoding="utf-8")), args.time_limit)
    Path(args.output).write_text(json.dumps(answer, ensure_ascii=False, indent=2), encoding="utf-8")
