"""Maximize the full P0111 distinct-match objective with an exact lazy-constraint model.

If k drivers change their menus, couple the common drivers' choices identically
in the two markets. The number of distinct selected orders can increase by at
most k in any outcome. The same inequality holds in expectation.
At a tested menu system S, bound each changed-driver indicator by the number of
removed offers for a full menu and by the symmetric difference otherwise.
This gives a linear upper cut, equal to the exact objective at S. Separating
these cuts at integer incumbents enforces the original objective on its entire
finite domain, up to the solver's numerical tolerances.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path
import time

import gurobipy as gp
import numpy as np


def time_budget(value):
    seconds = float(value)
    if not 0 < seconds <= 3600:
        raise ValueError("Time budget must be in (0, 3600] seconds")
    return seconds


def solve(path, seconds, output, threads=1, trace=None):
    seconds = time_budget(seconds)
    started = time.perf_counter() if trace is None else trace.start
    output.mkdir(parents=True, exist_ok=False)
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw)
    drivers, orders, b = data["D"], data["O"], data["b"]
    n, m = len(drivers), len(orders)
    u = np.array([[float(data["u_do"][d][o]) for o in orders] for d in drivers])
    decline = np.array([float(data["u_decline"][d]) for d in drivers])
    del raw, data["u_do"]
    best_b = np.partition(u, m - b)[:, -b:].sum(axis=1)
    upper = min(float(m), math.fsum(best_b / (decline + best_b)) + 1e-8)
    single_max = u.max(axis=1)
    single_max = single_max / (single_max + decline)
    # Variables are offers, menu lengths, and the objective theta.
    e = n * m
    theta_idx = e + n
    static_cut = n + m
    starts = np.arange(0, 2 * (e + n) + 3, 2, dtype=np.int32)
    starts[-1] -= 1
    indices = np.empty(2 * (e + n) + 1, dtype=np.int32)
    coef = np.ones(len(indices))
    indices[: 2 * e : 2] = np.repeat(np.arange(n, dtype=np.int32), m)
    indices[1 : 2 * e : 2] = n + np.tile(np.arange(m, dtype=np.int32), n)
    indices[2 * e : -1 : 2] = np.arange(n, dtype=np.int32)
    indices[2 * e + 1 : -1 : 2] = indices[-1] = static_cut
    coef[2 * e : -1 : 2] = -1
    coef[2 * e + 1 : -1 : 2] = -single_max
    best_score = -1.0
    witness = None
    first = None
    count = 0
    cuts = 0
    errors = []
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole", 0)
        env.start()
        with gp.loadModel(
            env=env,
            numvars=theta_idx + 1,
            numconstrs=static_cut + 1,
            modelsense=-1,
            obj=np.r_[np.zeros(theta_idx), 1.0],
            vtype=np.r_[np.full(e, b"B"), np.full(n + 1, b"C")],
            ub=np.r_[np.ones(e), np.full(n, b), upper],
            rhs=np.r_[np.zeros(n), np.full(m, data["a"]), 0.0],
            sense=np.r_[np.full(n, b"="), np.full(m + 1, b"<")],
            constr_csc=(coef, indices, starts),
        ) as model:
            del coef, indices, starts
            model.Params.Threads = threads
            model.Params.LazyConstraints = 1
            model.Params.TimeLimit = max(0.0, seconds - (time.perf_counter() - started))
            model.Params.LogFile = str((output / "gurobi.log").resolve())
            variables = model.getVars()
            theta = variables[theta_idx]
            if trace is not None:
                trace.configure(model)
                model.Params.TimeLimit = max(0.0, seconds - (time.perf_counter() - started))

            def separate(mod, where):
                nonlocal best_score, witness, first, count, cuts
                if trace is not None:
                    trace.observe(mod, where)
                if where != gp.GRB.Callback.MIPSOL:
                    return
                try:
                    values = mod.cbGetSolution(variables)
                    chosen = np.flatnonzero(np.array(values[:e]) > 0.5)
                    di, oj = chosen // m, chosen % m
                    length = np.bincount(di, minlength=n)
                    if length.max() > b or np.bincount(oj, minlength=m).max() > data["a"]:
                        raise ValueError("Nonfeasible integer point at MIPSOL")
                    v = u[di, oj]
                    p = v / (decline + np.bincount(di, weights=v, minlength=n))[di]
                    score = math.fsum(-np.expm1(np.bincount(oj, weights=np.log1p(-p), minlength=m)))
                    count += 1
                    improved = score > best_score
                    if improved:
                        best_score, witness = score, chosen.tolist()
                        if trace is not None:
                            trace.dispatch(witness, score, values[theta_idx])
                        if score > 0 and first is None:
                            first = time.perf_counter() - started
                        (output / "progress.json").write_text(
                            json.dumps(
                                dict(
                                    evaluated_feasible_value=score,
                                    elapsed_seconds=time.perf_counter() - started,
                                    first_nonempty_seconds=first,
                                    integer_solutions_checked=count,
                                )
                            ),
                            encoding="utf8",
                        )
                    if values[theta_idx] <= score + 1e-7:
                        return
                    coeffs = np.where(length[di] == b, 1.0, 2.0).tolist()
                    lhs = gp.LinExpr(coeffs, [variables[j] for j in chosen])
                    partial = np.flatnonzero(length < b)
                    lhs.addTerms([-1.0] * len(partial), [variables[e + i] for i in partial])
                    lhs.addTerms(1.0, theta)
                    mod.cbLazy(lhs <= score + len(chosen) + 1e-9)
                    cuts += 1
                    if count == 1 or (count <= 50 and witness == chosen.tolist()):
                        values[theta_idx] = score
                        mod.cbSetSolution(variables, values)
                except Exception as exc:
                    errors.append(str(exc))
                    mod.terminate()

            model.optimize(separate)
            if trace is not None:
                trace.finish(model)
            if errors:
                raise RuntimeError(errors[0])
            status, native, bound = model.Status, model.Runtime, model.ObjBound
            native_value = model.ObjVal if model.SolCount else None
    if witness is None or best_score <= 0:
        raise RuntimeError("No positive feasible menu system was observed")
    menus = {d: [] for d in drivers}
    for j in witness:
        menus[drivers[j // m]].append(orders[j % m])
    (output / "solution.json").write_text(
        json.dumps({"menus": menus, "objective_value": best_score}), encoding="utf8"
    )
    report = dict(
        instance_sha256=sha,
        gurobi=list(gp.gurobi.version()),
        first_positive_seconds=first,
        budget_seconds=seconds,
        time_seconds=native,
        wall_seconds=time.perf_counter() - started,
        native_status=status,
        native_incumbent=native_value,
        best_evaluated_incumbent=best_score,
        native_upper_bound=bound,
        independent_upper_bound=upper,
        integer_solutions_checked=count,
        lazy_cuts=cuts,
    )
    (output / "report.json").write_text(
        json.dumps(report, allow_nan=False, indent=2), encoding="utf8"
    )
    print(json.dumps(report, allow_nan=False), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, help="Input instance.json")
    parser.add_argument("seconds", nargs="?", type=time_budget, default=3600,
                        help="End-to-end solve budget in seconds (default and maximum 3600)")
    parser.add_argument(
        "output", type=Path, help="New output directory for the witness, progress and solver log"
    )
    args = parser.parse_args()
    solve(args.instance, args.seconds, args.output)
