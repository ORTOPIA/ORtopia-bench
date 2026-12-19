"""Cold Gurobi MIQCP for the public heterogeneous P0095 generator.

Run from the problem directory with an instance path and a new JSON report path.
All SKU bits remain in the optimizer. Aggregating coefficients and multiplying
the fractional objective by its positive denominator eliminates the lifted
SKU-segment products without an approximation.
"""

import argparse
import json
import math
from pathlib import Path
import time

import gurobipy as gp
import numpy as np
from scipy import sparse

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "solver_code"))
from ranked_assortment import population, limits, encoded_plan, check_overlap, global_upper


def time_budget(value):
    seconds = float(value)
    if not 0 < seconds <= 3600:
        raise ValueError("Time budget must be in (0, 3600] seconds")
    return seconds


def solve_gurobi(data, duration=3600, threads=1, focus_feasibility=False, trace=None):
    duration = time_budget(duration)
    start = time.monotonic() if trace is None else trace.start
    items, resources, delta, returns, den = population(data)
    n = len(items)
    scale = math.sqrt(n)
    # The last seven rows define one base score plus six group aggregates.
    # Stream directly into Gurobi's sparse matrix representation for large n.
    matrix = sparse.vstack(
        [sparse.csr_matrix(resources.T), sparse.csr_matrix(items.T / scale)], format="csc"
    )
    cap = limits(data)
    best_bound = global_upper(data, items, returns)
    agghi = items.sum(axis=0) / scale
    del items, resources
    first_positive = None

    def observe(model, where):
        nonlocal first_positive
        if trace is not None:
            trace.observe(model, where, scale)
            if where == gp.GRB.Callback.MIPSOL:
                trace.assortment(model, variables, n, scale)
        if where == gp.GRB.Callback.MIPSOL and first_positive is None:
            value = model.cbGet(gp.GRB.Callback.MIPSOL_OBJ)
            if value > 1e-8:
                first_positive = {
                    "elapsed_seconds": time.monotonic() - start,
                    "objective": float(value * scale),
                }

    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole", 0)
        env.setParam("Threads", threads)
        env.start()
        with gp.loadModel(
            env=env,
            numvars=n,
            numconstrs=12,
            modelsense=-1,
            vtype=np.full(n, b"B"),
            sense=np.array([b"<"] * 5 + [b"="] * 7),
            rhs=np.r_[cap, np.zeros(7)],
            constr_csc=(matrix.data, matrix.indices, matrix.indptr),
        ) as m:
            del matrix
            rows = m.getConstrs()
            agg = [
                m.addVar(lb=0, ub=float(upper) * (1 + 1e-10), column=gp.Column([-1.0], [rows[5 + k]]))
                for k, upper in enumerate(agghi)
            ]
            z = m.addVars(3, 3, lb=0, ub=1)
            y = m.addVars(3, 3, vtype=gp.GRB.BINARY)
            for j in range(3):
                m.addConstr(gp.quicksum(z[j, k] for k in range(3)) == agg[1 + j] * (scale / delta[j]))
                for k in (0, 1):
                    m.addConstr(y[j, k + 1] <= y[j, k])
                    m.addConstr(y[j, k] <= z[j, k])
                m.addConstr(z[j, 1] <= y[j, 0])
            score = m.addVar(lb=0, ub=best_bound / scale)
            denom = 1 + gp.quicksum(den[j, k] * z[j, k] for j in range(3) for k in range(3))
            numerator = agg[0] + gp.quicksum(
                returns[j, k] * agg[4 + j] * z[j, k] for j in range(3) for k in range(3)
            )
            m.addQConstr(score * denom <= numerator)
            m.setObjective(score, gp.GRB.MAXIMIZE)
            if focus_feasibility:
                # Solver-owned heuristics use the same full model and no supplied incumbent.
                m.Params.Presolve = 0
                m.Params.MIPFocus = 1
                m.Params.NoRelHeurTime = min(120, duration / 3)
            m.Params.NonConvex = 2
            if trace is not None:
                m.update()
                variables = m.getVars()
                trace.configure(m)
            m.Params.TimeLimit = max(0.0, duration - (time.monotonic() - start))
            m.optimize(observe)
            if trace is not None:
                trace.finish(m, scale)
            elapsed = time.monotonic() - start
            report = {
                "solver": "Gurobi",
                "version": list(gp.gurobi.version()),
                "mip_start": False,
                "focus_feasibility": focus_feasibility,
                "direct_decisions": n,
                "linear_rows": m.NumConstrs,
                "quadratic_rows": m.NumQConstrs,
                "variables": m.NumVars,
                "threads": threads,
                "explicit_memory_limit": False,
                "budget_seconds": duration,
                "gurobi_runtime_seconds": m.Runtime,
                "wall_seconds": elapsed,
                "raw_status": m.Status,
                "peak_memory_gb": m.MaxMemUsed,
                "solution_count": m.SolCount,
                "first_positive": first_positive,
                "independent_bound": best_bound,
            }
            if m.ObjBound < gp.GRB.INFINITY:
                report["gurobi_bound"] = m.ObjBound * scale
            if m.SolCount:
                bits = np.asarray(m.getAttr("X")[:n]) > 0.5
                # Reconstruct the same unscaled breakpoint mass at the returned
                # SKU vector. Reoptimize just its nine levels if numeric tolerances
                # caused a small discrepancy in the QCP's auxiliary variables.
                from ranked_assortment import best_levels

                items, _, delta, returns, den = population(data)
                actual, levels, flags = best_levels(items[bits].sum(axis=0), delta, returns, den)
                answer = {"objective": actual, "retail_plan": encoded_plan(bits, levels, flags)}
                report["native_objective"] = m.ObjVal * scale
                report["native_sku_replay"] = {
                    "objective": actual,
                    "validation": check_overlap(data, answer),
                }
                return report, answer
            return report, None


def find_nonempty(data, duration=3600):
    """Solve exact projected primal feasibility; then lift and check all original rows."""
    duration = time_budget(duration)
    from ranked_assortment import best_levels

    start = time.monotonic()
    items, resources, delta, returns, den = population(data)
    cap = limits(data)
    n = len(items)
    matrix = sparse.vstack(
        [sparse.csr_matrix(resources.T), sparse.csr_matrix(resources[:, 0][None, :])], format="csc"
    )
    with gp.Env(empty=True) as env:
        env.setParam("Threads", 1)
        env.setParam("LogToConsole", 0)
        env.start()
        with gp.loadModel(
            env=env,
            numvars=n,
            numconstrs=6,
            vtype=np.full(n, b"B"),
            sense=np.array([b"<"] * 5 + [b">"]),
            rhs=np.r_[cap, 1],
            constr_csc=(matrix.data, matrix.indices, matrix.indptr),
        ) as m:
            del matrix
            m.Params.TimeLimit = max(0.0, duration - (time.monotonic() - start))
            m.optimize()
            result = {
                "mode": "nonempty_primal_feasibility",
                "solver": "Gurobi",
                "version": list(gp.gurobi.version()),
                "direct_decisions": n,
                "native_runtime_seconds": m.Runtime,
                "status": m.Status,
                "solution_count": m.SolCount,
                "mip_start": False,
                "budget_seconds": duration,
            }
            if not m.SolCount:
                return result, None
            x = np.asarray(m.getAttr("X")) > 0.5
            value, z, y = best_levels(items[x].sum(axis=0), delta, returns, den)
            answer = {"retail_plan": encoded_plan(x, z, y), "objective": value}
            result.update(
                selected_items=int(x.sum()),
                objective=value,
                validation=check_overlap(data, answer),
                verified_wall_seconds=time.monotonic() - start,
            )
            if not x.any() or not result["validation"]["passed"]:
                raise ValueError("Returned vector did not yield a verified nonempty selection")
            return result, answer


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("instance", type=Path)
    cli.add_argument("report", type=Path)
    cli.add_argument("--solution", type=Path)
    cli.add_argument("--seconds", type=time_budget, default=3600, help="Solve budget in seconds (default and maximum 3600)")
    cli.add_argument("--focus-feasibility", action="store_true")
    cli.add_argument(
        "--nonempty-feasibility",
        action="store_true",
        help="Solve only for a nonempty feasible selection and replay its segment decisions",
    )
    args = cli.parse_args()
    data = json.loads(args.instance.read_bytes())
    if args.nonempty_feasibility:
        report, answer = find_nonempty(data, args.seconds)
    else:
        report, answer = solve_gurobi(
            data, args.seconds, focus_feasibility=args.focus_feasibility
        )
    if answer and args.solution:
        with args.solution.open("x", encoding="utf8") as out:
            json.dump(answer, out, separators=(",", ":"), allow_nan=False)
    with args.report.open("x", encoding="utf8") as out:
        json.dump(report, out, indent=2, allow_nan=False)
    print(json.dumps(report, allow_nan=False))


if __name__ == "__main__":
    main()
