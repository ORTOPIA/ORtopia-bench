from pathlib import Path
import sys
benchmark_tools = next(parent / "tools/generators" for parent in Path(__file__).resolve().parents if (parent / "tools/generators/problem_index.json").is_file())
sys.path.insert(0, str(benchmark_tools))
sys.path.insert(0, str(Path(__file__).resolve().parent))
#!/usr/bin/env python3
import argparse
import json
import math
import sys
import time

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
from selected_model_check import check_partition


def validate_instance(data):
    if not isinstance(data, dict):
        raise ValueError("Input instance must be a JSON object")

    if "metadata" not in data:
        raise ValueError("Missing required field: metadata")
    metadata = data["metadata"]
    if not isinstance(metadata, dict):
        raise ValueError("Field metadata must be an object")

    for field in ("instance_id", "size", "scale", "seed", "generator"):
        if field not in metadata:
            raise ValueError(f"Missing required field: metadata.{field}")

    instance_id = metadata["instance_id"]
    if not isinstance(instance_id, str):
        raise ValueError("metadata.instance_id must be a string")
    if metadata["size"] not in {"small", "medium", "large"}:
        raise ValueError("metadata.size must be one of small, medium, large")
    if (
        isinstance(metadata["scale"], bool)
        or not isinstance(metadata["scale"], int)
        or metadata["scale"] < 1
    ):
        raise ValueError("metadata.scale must be a positive integer")
    if isinstance(metadata["seed"], bool) or not isinstance(metadata["seed"], int):
        raise ValueError("metadata.seed must be an integer")
    if not isinstance(metadata["generator"], str):
        raise ValueError("metadata.generator must be a string")

    # Accept the fixed-model V/R/a/c representation without changing its values.
    if all(key in data for key in ('V', 'R', 'a', 'c')):
        V, R = data['V'], data['R']
        if len(set(V)) != len(V) or len(set(R)) != len(R):
            raise ValueError('V and R identifiers must be unique')
        if set(data['a']) != set(V) or set(data['c']) != set(R):
            raise ValueError('a/c keys must exactly cover V/R')
        if any(set(data['a'][i]) != set(R) for i in V):
            raise ValueError('Each a row must exactly cover R')
        data = dict(data, incidence=[[data['a'][i][r] for r in R] for i in V],
                    route_costs=[data['c'][r] for r in R])
    if "incidence" not in data:
        raise ValueError("Missing required field: incidence")
    if "route_costs" not in data:
        raise ValueError("Missing required field: route_costs")

    incidence = data["incidence"]
    costs = data["route_costs"]
    if not isinstance(incidence, list):
        raise ValueError("incidence must be a two-dimensional array")
    if not isinstance(costs, list):
        raise ValueError("route_costs must be an array")

    n_customers = len(incidence)
    n_routes = len(costs)

    for i, row in enumerate(incidence):
        if not isinstance(row, list):
            raise ValueError(f"incidence[{i}] must be an array")
        if len(row) != n_routes:
            raise ValueError(
                f"incidence must have shape {n_customers} by {n_routes}; "
                f"row {i} has length {len(row)}"
            )
        for r, value in enumerate(row):
            if isinstance(value, bool) or not isinstance(value, (int, float)):
                raise ValueError(f"incidence[{i}][{r}] must be 0 or 1")
            if value not in (0, 1):
                raise ValueError(f"incidence[{i}][{r}] must be 0 or 1")

    for r, value in enumerate(costs):
        if (
            isinstance(value, bool)
            or not isinstance(value, (int, float))
            or not math.isfinite(float(value))
        ):
            raise ValueError(f"route_costs[{r}] must be a finite real number")

    return instance_id, incidence, costs


def status_name(code):
    names = {
        GRB.LOADED: "LOADED",
        GRB.OPTIMAL: "OPTIMAL",
        GRB.INFEASIBLE: "INFEASIBLE",
        GRB.INF_OR_UNBD: "INF_OR_UNBD",
        GRB.UNBOUNDED: "UNBOUNDED",
        GRB.CUTOFF: "CUTOFF",
        GRB.ITERATION_LIMIT: "ITERATION_LIMIT",
        GRB.NODE_LIMIT: "NODE_LIMIT",
        GRB.TIME_LIMIT: "TIME_LIMIT",
        GRB.SOLUTION_LIMIT: "SOLUTION_LIMIT",
        GRB.INTERRUPTED: "INTERRUPTED",
        GRB.NUMERIC: "NUMERIC",
        GRB.SUBOPTIMAL: "SUBOPTIMAL",
        GRB.USER_OBJ_LIMIT: "USER_OBJ_LIMIT",
        GRB.WORK_LIMIT: "WORK_LIMIT",
        GRB.MEM_LIMIT: "MEM_LIMIT",
    }
    return names.get(code, f"STATUS_{code}")


def remaining(deadline):
    return max(0.0, deadline - time.monotonic())


def set_budget(model, deadline):
    model.Params.TimeLimit = remaining(deadline)


def coefficient_statistics(model):
    matrix_values = []
    objective_values = []
    bound_values = []

    for var in model.getVars():
        objective_values.append(float(var.Obj))
        bound_values.append(float(var.LB))
        bound_values.append(float(var.UB))

    for constr in model.getConstrs():
        expr = model.getRow(constr)
        for position in range(expr.size()):
            matrix_values.append(float(expr.getCoeff(position)))

    def stats(values):
        if not values:
            return None
        absolute = [abs(value) for value in values]
        return {
            "min": min(values),
            "max": max(values),
            "min_abs": min(absolute),
            "max_abs": max(absolute),
        }

    return {
        "matrix": stats(matrix_values),
        "objective": stats(objective_values),
        "bounds": stats(bound_values),
    }


def quality(model):
    if int(model.SolCount) <= 0:
        return {}
    result = {"sol_count": int(model.SolCount)}
    for key, attribute in (
        ("constr_vio", "ConstrVio"),
        ("bound_vio", "BoundVio"),
        ("int_vio", "IntVio"),
    ):
        try:
            result[key] = float(model.getAttr(attribute))
        except Exception:
            pass
    return result


def write_result(path, result):
    with open(path, "w", encoding="utf-8") as output:
        json.dump(result, output, indent=2, allow_nan=False)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--time-limit", required=True, type=float)
    parser.add_argument("--validate-only", action="store_true")
    args = parser.parse_args()

    if args.time_limit < 0 or not math.isfinite(args.time_limit):
        raise ValueError("--time-limit must be a finite nonnegative number")

    start = time.monotonic()
    deadline = start + args.time_limit
    instance_id = None
    result = None

    try:
        with open(args.instance, "r", encoding="utf-8") as input_file:
            data = json.load(input_file)

        if 'sparse_route_data' in data:
            from pathlib import Path
            import importlib.util
            from route_incidence_check import decode_column_data
            instance_id=data['metadata']['instance_id']
            if args.validate_only:
                n,nr,*_=decode_column_data(data)
                result=dict(instance_id=instance_id,status='VALIDATED',objective_value=None,variables={},
                            solver_metadata=dict(actual_counts=dict(variables=nr,constraints=n)),error=None)
            else:
                # The standalone generator embeds the identical native sparse model implementation.
                entry=Path(__file__).resolve().parents[1]/'generator.py'
                spec=importlib.util.spec_from_file_location('route_generator',entry)
                bundle=importlib.util.module_from_spec(spec)
                spec.loader.exec_module(bundle)
                bundle._begin_case_budget(min(3600.,deadline-time.monotonic()))
                bundle._set_incumbent_checkpoint(Path(args.output).with_suffix('.latest-incumbent.npz'))
                adapter=bundle._load_component('generator.py','route_adapter')
                result=adapter.solve_generated(data,None)
                result['instance_id']=instance_id
            write_result(args.output,result)
            return
        instance_id, incidence, costs = validate_instance(data)

        model = gp.Model("binary_set_partitioning")
        model.Params.Threads = 2
        model.Params.TimeLimit = max(0.0, args.time_limit)
        try:
            model.Params.InfUnbdInfo = 1
        except Exception:
            pass

        n_routes = len(costs)
        route_vars = model.addVars(n_routes, vtype=GRB.BINARY, name="lambda")

        for customer, row in enumerate(incidence):
            model.addConstr(
                gp.quicksum(row[route] * route_vars[route] for route in range(n_routes))
                == 1,
                name=f"ExactCustomerCoverage[{customer}]",
            )

        model.setObjective(
            gp.quicksum(costs[route] * route_vars[route] for route in range(n_routes)),
            GRB.MINIMIZE,
        )
        model.update()
        statistics = coefficient_statistics(model)

        if args.validate_only:
            result = {
                "instance_id": instance_id,
                "status": "VALIDATED",
                "objective_value": None,
                "variables": {},
                "runtime_seconds": time.monotonic() - start,
                "mip_gap": None,
                "solver_metadata": {"coefficient_statistics": statistics},
                "error": None,
            }
            write_result(args.output, result)
            return

        set_budget(model, deadline)
        checked_optimize(model,)

        initial_code = int(model.Status)
        solver_metadata = {
            "raw_status": initial_code,
            "coefficient_statistics": statistics,
            "status_rechecks": [],
        }

        if initial_code == GRB.INF_OR_UNBD:
            solver_metadata["initial_status"] = status_name(initial_code)
            if remaining(deadline) > 0.01:
                model.Params.DualReductions = 0
                set_budget(model, deadline)
                model.reset()
                checked_optimize(model,)
                solver_metadata["status_rechecks"].append(
                    {
                        "parameter_changes": {"DualReductions": 0},
                        "raw_status": int(model.Status),
                        "status": status_name(int(model.Status)),
                        "incumbent_found": int(model.SolCount) > 0,
                    }
                )
            else:
                solver_metadata["diagnostics_skipped_due_to_budget"] = [
                    "DualReductions recheck"
                ]

        code = int(model.Status)
        solver_metadata["raw_status"] = code

        if code == GRB.INFEASIBLE:
            if remaining(deadline) > 0.01:
                try:
                    set_budget(model, deadline)
                    model.computeIIS()
                    solver_metadata["iis_constraints"] = [
                        constraint.ConstrName
                        for constraint in model.getConstrs()
                        if constraint.IISConstr
                    ]
                except Exception as exc:
                    solver_metadata["iis_error"] = str(exc)
            else:
                solver_metadata["diagnostics_skipped_due_to_budget"] = ["IIS"]

        solver_metadata.update(quality(model))

        values = {}
        objective_value = None
        mip_gap = None
        if int(model.SolCount) > 0:
            values = {
                "lambda": [float(route_vars[route].X) for route in range(n_routes)]
            }
            objective_value = float(model.ObjVal)
            validation = check_partition(incidence, costs, values["lambda"], objective_value)
            if not validation["passed"]: raise ValueError("Selected TeX partition/domain check failed")
            try:
                mip_gap = float(model.MIPGap)
            except Exception:
                pass

        result = {
            "instance_id": instance_id,
            "status": status_name(code),
            "objective_value": objective_value,
            "variables": values,
            "runtime_seconds": float(model.Runtime),
            "mip_gap": mip_gap,
            "solver_metadata": solver_metadata,
            "error": None,
            "validation": validation if int(model.SolCount)>0 else None,
            "coded_model_validation": getattr(model,"_full_constraint_validation",None),
        }
    except Exception as exc:
        result = {
            "instance_id": instance_id,
            "status": "ERROR",
            "objective_value": None,
            "variables": {},
            "runtime_seconds": time.monotonic() - start,
            "mip_gap": None,
            "solver_metadata": {},
            "error": str(exc),
        }

    write_result(args.output, result)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
