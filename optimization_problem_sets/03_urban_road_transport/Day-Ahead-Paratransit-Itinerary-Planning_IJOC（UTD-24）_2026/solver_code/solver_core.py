"""SIPPAR extensive-form solver for folder 14.

Required JSON fields:
- I, Omega, W, f
- ell_i, p_omega, v_r
- I_omega, R_iomega, R_iomega_in, R_omega_ns, A_omega
- alpha_ir_omega, beta_ir_omega, c_rs_omega

Optional JSON fields:
- R_all
"""

import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)


def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)


def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


def _require_list(data, field_name):
    value = data.get(field_name)
    if not isinstance(value, list) or not value:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value


def _require_dict(data, field_name):
    value = data.get(field_name)
    if not isinstance(value, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value


def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))


def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.OutputFlag = 0
    return model


def _arc_tuple(arc, field_name):
    if not isinstance(arc, (list, tuple)) or len(arc) != 2:
        raise ValueError(f"Each element of {field_name} must be a pair (r,s).")
    return arc[0], arc[1]


def solve(data):
    start_time = time_module.time()

    itineraries = _require_list(data, "I")
    scenarios = _require_list(data, "Omega")
    ell_i = _require_dict(data, "ell_i")
    p_omega = _require_dict(data, "p_omega")
    I_omega = _require_dict(data, "I_omega")
    R_iomega = _require_dict(data, "R_iomega")
    R_iomega_in = _require_dict(data, "R_iomega_in")
    R_omega_ns = _require_dict(data, "R_omega_ns")
    A_omega = _require_dict(data, "A_omega")
    alpha_ir_omega = _require_dict(data, "alpha_ir_omega")
    beta_ir_omega = _require_dict(data, "beta_ir_omega")
    c_rs_omega = _require_dict(data, "c_rs_omega")
    v_r = _require_dict(data, "v_r")

    W = float(data["W"])
    f_cost = float(data["f"])

    itinerary_route_union = {i: set() for i in itineraries}
    scenario_itineraries = {}
    scenario_routes = {}
    scenario_in_routes = {}
    scenario_noshow = {}
    scenario_arcs = {}

    for omega in scenarios:
        active_itineraries = _lookup(I_omega, omega, "I_omega")
        if not isinstance(active_itineraries, list):
            raise ValueError(f"I_omega[{omega!r}] must be a list.")
        scenario_itineraries[omega] = active_itineraries

        route_union = set()
        inbound_union = set()
        for itinerary in active_itineraries:
            routes = _dig(R_iomega, [omega, itinerary], "R_iomega")
            inbound_routes = _dig(R_iomega_in, [omega, itinerary], "R_iomega_in")
            if not isinstance(routes, list) or not isinstance(inbound_routes, list):
                raise ValueError(f"R_iomega and R_iomega_in must map to lists for ({omega!r}, {itinerary!r}).")
            route_union.update(routes)
            inbound_union.update(inbound_routes)
            itinerary_route_union[itinerary].update(routes)
        scenario_routes[omega] = route_union
        scenario_in_routes[omega] = inbound_union

        noshow_routes = _lookup(R_omega_ns, omega, "R_omega_ns")
        if not isinstance(noshow_routes, list):
            raise ValueError(f"R_omega_ns[{omega!r}] must be a list.")
        scenario_noshow[omega] = set(noshow_routes)

        raw_arcs = _lookup(A_omega, omega, "A_omega")
        if not isinstance(raw_arcs, list):
            raise ValueError(f"A_omega[{omega!r}] must be a list.")
        scenario_arcs[omega] = [_arc_tuple(arc, f"A_omega[{omega!r}]") for arc in raw_arcs]

    route_all = data.get("R_all")
    if route_all is None:
        all_routes = set()
        for routes in itinerary_route_union.values():
            all_routes.update(routes)
        route_all = list(all_routes)
    elif not isinstance(route_all, list) or not route_all:
        raise ValueError("R_all must be a non-empty list when provided.")

    model = _new_model("SIPPAR")
    model.ModelSense = GRB.MINIMIZE

    x = {i: model.addVar(vtype=GRB.BINARY, name=f"x_{i}") for i in itineraries}
    y = {}
    a = {}
    b = {}
    z = {}

    for omega in scenarios:
        for itinerary in scenario_itineraries[omega]:
            for route in _dig(R_iomega, [omega, itinerary], "R_iomega"):
                y[(omega, itinerary, route)] = model.addVar(vtype=GRB.BINARY, name=f"y_{omega}_{itinerary}_{route}")
            for route in _dig(R_iomega_in, [omega, itinerary], "R_iomega_in"):
                a[(omega, itinerary, route)] = model.addVar(vtype=GRB.BINARY, name=f"a_{omega}_{itinerary}_{route}")

            b_routes = (
                set(_dig(R_iomega, [omega, itinerary], "R_iomega")).intersection(scenario_in_routes[omega])
                - scenario_noshow[omega]
            )
            for route in b_routes:
                b[(omega, itinerary, route)] = model.addVar(vtype=GRB.BINARY, name=f"b_{omega}_{itinerary}_{route}")

        for route_i, route_j in scenario_arcs[omega]:
            z[(omega, route_i, route_j)] = model.addVar(vtype=GRB.BINARY, name=f"z_{omega}_{route_i}_{route_j}")

    objective = gp.quicksum(float(_lookup(ell_i, i, "ell_i")) * x[i] for i in itineraries)
    for omega in scenarios:
        scenario_expr = gp.LinExpr()
        for itinerary in scenario_itineraries[omega]:
            for route in _dig(R_iomega, [omega, itinerary], "R_iomega"):
                scenario_expr += (
                    f_cost + float(_lookup(v_r, route, "v_r"))
                    - (
                        float(_dig(beta_ir_omega, [omega, itinerary, route], "beta_ir_omega"))
                        if route not in scenario_noshow[omega]
                        else 0.0
                    )
                ) * y[(omega, itinerary, route)]

            for route in _dig(R_iomega_in, [omega, itinerary], "R_iomega_in"):
                scenario_expr += float(_dig(alpha_ir_omega, [omega, itinerary, route], "alpha_ir_omega")) * a[
                    (omega, itinerary, route)
                ]

            for route in (
                set(_dig(R_iomega, [omega, itinerary], "R_iomega")).intersection(scenario_in_routes[omega])
                - scenario_noshow[omega]
            ):
                scenario_expr += -float(_dig(beta_ir_omega, [omega, itinerary, route], "beta_ir_omega")) * b[
                    (omega, itinerary, route)
                ]

        for route_i, route_j in scenario_arcs[omega]:
            scenario_expr += (
                float(_dig(c_rs_omega, [omega, route_i, route_j], "c_rs_omega")) - f_cost
            ) * z[(omega, route_i, route_j)]
        objective += float(_lookup(p_omega, omega, "p_omega")) * scenario_expr
    model.setObjective(objective)

    model.addConstr(gp.quicksum(x[i] for i in itineraries) <= W, name="c4")

    for route in route_all:
        covering_itineraries = [i for i in itineraries if route in itinerary_route_union[i]]
        model.addConstr(gp.quicksum(x[i] for i in covering_itineraries) == 1.0, name=f"c5_{route}")

    for omega in scenarios:
        for route in scenario_noshow[omega]:
            in_vars = [
                a[(omega, itinerary, route)]
                for itinerary in scenario_itineraries[omega]
                if (omega, itinerary, route) in a
            ]
            out_vars = [
                y[(omega, itinerary, route)]
                for itinerary in scenario_itineraries[omega]
                if (omega, itinerary, route) in y
            ]
            model.addConstr(gp.quicksum(in_vars) + gp.quicksum(out_vars) == 1.0, name=f"c6_{omega}_{route}")

        for route in scenario_in_routes[omega] - scenario_noshow[omega]:
            lhs = gp.quicksum(
                a[(omega, itinerary, route)]
                for itinerary in scenario_itineraries[omega]
                if (omega, itinerary, route) in a
            )
            rhs = gp.quicksum(
                b[(omega, itinerary, route)]
                for itinerary in scenario_itineraries[omega]
                if (omega, itinerary, route) in b
            )
            model.addConstr(lhs == rhs, name=f"c7_{omega}_{route}")

        for route in scenario_routes[omega]:
            outgoing = gp.quicksum(
                z[(omega, route, route_j)]
                for route_i, route_j in scenario_arcs[omega]
                if route_i == route
            )
            incoming = gp.quicksum(
                z[(omega, route_i, route)]
                for route_i, route_j in scenario_arcs[omega]
                if route_j == route
            )
            route_outsource = gp.quicksum(
                y[(omega, itinerary, route)]
                for itinerary in scenario_itineraries[omega]
                if (omega, itinerary, route) in y
            )
            model.addConstr(outgoing <= route_outsource, name=f"c8_{omega}_{route}")
            model.addConstr(incoming <= route_outsource, name=f"c9_{omega}_{route}")

        for itinerary in scenario_itineraries[omega]:
            y_non_ns = gp.quicksum(
                y[(omega, itinerary, route)]
                for route in _dig(R_iomega, [omega, itinerary], "R_iomega")
                if route not in scenario_noshow[omega]
            )
            a_sum = gp.quicksum(
                a[(omega, itinerary, route)] for route in _dig(R_iomega_in, [omega, itinerary], "R_iomega_in")
            )
            b_sum = gp.quicksum(
                b[(omega, itinerary, route)]
                for route in (
                    set(_dig(R_iomega, [omega, itinerary], "R_iomega")).intersection(scenario_in_routes[omega])
                    - scenario_noshow[omega]
                )
            )
            model.addConstr(y_non_ns + a_sum + b_sum <= x[itinerary], name=f"c10_{omega}_{itinerary}")

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName: v.X for v in model.getVars()} if has_solution else {},
        "solve_time_seconds": time_module.time() - start_time,
        "x_i": {str(i): (x[i].X if has_solution else None) for i in itineraries},
        "y_ir_omega": {
            f"{omega},{itinerary},{route}": (y[(omega, itinerary, route)].X if has_solution else None)
            for (omega, itinerary, route) in y
        },
        "a_ir_omega": {
            f"{omega},{itinerary},{route}": (a[(omega, itinerary, route)].X if has_solution else None)
            for (omega, itinerary, route) in a
        },
        "b_ir_omega": {
            f"{omega},{itinerary},{route}": (b[(omega, itinerary, route)].X if has_solution else None)
            for (omega, itinerary, route) in b
        },
        "z_rs_omega": {
            f"{omega},{route_i},{route_j}": (z[(omega, route_i, route_j)].X if has_solution else None)
            for (omega, route_i, route_j) in z
        },
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
