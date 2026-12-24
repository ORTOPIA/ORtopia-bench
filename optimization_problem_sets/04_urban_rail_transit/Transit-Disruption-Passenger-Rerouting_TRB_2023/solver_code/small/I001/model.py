import math

import gurobipy as gp
import numpy as np


_INSTANCE_SHA256 = "c552e123151a94e7fdd785e60bf3cfd60383ef7e6165d5981c9b36acef571b21"


def _coefficients(data):
    sets = data["sets"]
    params = data["parameters"]
    items = [(period, od) for period in sets["H"] for od in sets["K"]]
    demand = np.array([params["d_bar_hk"][period][od] for period, od in items], dtype=float)
    groups, path_item, beta, reference = [], [], [], []
    for item, (period, od) in enumerate(items):
        routes = sets["R_k"][od]
        groups.append(range(len(beta), len(beta) + len(routes)))
        for route in routes:
            path_item.append(item)
            beta.append(params["beta_hkr"][period][od][route])
            reference.append(params["f_tilde_hkr"][period][od][route])

    beta = np.array(beta, dtype=float)
    deviation = np.array(params["D"], dtype=float)
    summary = np.array(params["S"], dtype=float)
    response = np.array(params["A"], dtype=float)
    period_demand = summary @ demand
    uncertainty = params["uncertainty_set_parameters"]
    item_bounds = uncertainty["demand_bounds"]
    period_bounds = uncertainty["total_demand_bounds"]
    return {
        "groups": groups,
        "path_demand": demand[path_item],
        "beta": beta,
        "reference": np.array(reference, dtype=float),
        "Z0": float(params["Z_f_tilde"]),
        "rho": float(uncertainty["rho"]),
        "D": deviation,
        "SD": summary @ deviation,
        "AD": response @ deviation,
        "total_D": deviation.sum(axis=0),
        "u1_cost": item_bounds["upper_factor"] * demand - demand,
        "u2_cost": demand - item_bounds["lower_factor"] * demand,
        "v1_cost": period_bounds["upper_factor"] * period_demand - period_demand,
        "v2_cost": period_demand - period_bounds["lower_factor"] * period_demand,
        "u3_cost": float((uncertainty["Gamma"] - 1) * demand.sum()),
    }


def _dot(coefficients, variables):
    terms = [(float(coef), var) for coef, var in zip(coefficients, variables) if coef != 0]
    return gp.LinExpr([coef for coef, _ in terms], [var for _, var in terms])


def build_model(data):
    coef = _coefficients(data)
    n_item, n_deviation = coef["D"].shape
    n_period = coef["SD"].shape[0]
    n_path = len(coef["beta"])
    model = gp.Model("transit_disruption_routing")
    model.Params.NonConvex = 0
    model.Params.BarQCPConvTol = 1e-10
    model.Params.FeasibilityTol = 1e-9

    proportions = model.addVars(n_path, lb=0.0, ub=1.0, name="p")
    u1 = model.addVars(n_item, lb=0.0, name="u1")
    u2 = model.addVars(n_item, lb=0.0, name="u2")
    v1 = model.addVars(n_period, lb=0.0, name="v1")
    v2 = model.addVars(n_period, lb=0.0, name="v2")
    u3 = model.addVar(lb=0.0, name="u3")
    influences = model.addVars(range(1, 7), range(n_deviation), lb=-gp.GRB.INFINITY, name="y")
    norm = model.addVar(lb=0.0, name="norm_y1")

    for item, paths in enumerate(coef["groups"]):
        model.addConstr(gp.quicksum(proportions[path] for path in paths) == 1, name=f"partition[{item}]")
    for col in range(n_deviation):
        d_col = coef["D"][:, col]
        sd_col = coef["SD"][:, col]
        model.addConstr(influences[2, col] == _dot(d_col, u1.values()), name=f"item_upper[{col}]")
        model.addConstr(influences[3, col] == -_dot(d_col, u2.values()), name=f"item_lower[{col}]")
        model.addConstr(influences[4, col] == _dot(sd_col, v1.values()), name=f"period_upper[{col}]")
        model.addConstr(influences[5, col] == -_dot(sd_col, v2.values()), name=f"period_lower[{col}]")
        model.addConstr(influences[6, col] == float(coef["total_D"][col]) * u3, name=f"total_upper[{col}]")
        model.addConstr(
            gp.quicksum(influences[group, col] for group in range(1, 7))
            == _dot(coef["AD"][:, col], proportions.values()),
            name=f"balance[{col}]",
        )
    model.addQConstr(
        gp.quicksum(influences[1, col] * influences[1, col] for col in range(n_deviation)) <= norm * norm,
        name="norm_cone",
    )
    model.setObjective(
        coef["Z0"] - float(coef["beta"] @ coef["reference"])
        + _dot(coef["beta"] * coef["path_demand"], proportions.values())
        + coef["rho"] * norm
        + _dot(coef["u1_cost"], u1.values())
        + _dot(coef["u2_cost"], u2.values())
        + _dot(coef["v1_cost"], v1.values())
        + _dot(coef["v2_cost"], v2.values())
        + coef["u3_cost"] * u3,
        gp.GRB.MINIMIZE,
    )
    return model, (coef, proportions, u1, u2, v1, v2, u3)


def _pack_solution(coef, proportions, u1, u2, v1, v2, u3):
    y2 = coef["D"].T @ u1
    y3 = -(coef["D"].T @ u2)
    y4 = coef["SD"].T @ v1
    y5 = -(coef["SD"].T @ v2)
    y6 = coef["total_D"] * u3
    y1 = coef["AD"].T @ proportions - (y2 + y3 + y4 + y5 + y6)
    norm = math.hypot(*y1)
    decisions = {"u3": float(u3), "norm_y1": norm}
    for name, vector in (("p", proportions), ("u1", u1), ("u2", u2), ("v1", v1), ("v2", v2)):
        decisions.update((f"{name}[{index}]", float(value)) for index, value in enumerate(vector))
    for group, vector in enumerate((y1, y2, y3, y4, y5, y6), start=1):
        decisions.update((f"y[{group},{col}]", float(value)) for col, value in enumerate(vector))
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0077",
        "instance_sha256": _INSTANCE_SHA256,
        "decisions": decisions,
        "objective_value": _value(coef, decisions),
    }


def _value(coef, decisions):
    proportions = np.array([decisions[f"p[{index}]"] for index in range(len(coef["beta"]))])
    total = coef["Z0"] + float(coef["beta"] @ (coef["path_demand"] * proportions - coef["reference"]))
    total += coef["rho"] * math.hypot(*(decisions[f"y[1,{col}]"] for col in range(coef["D"].shape[1])))
    for name in ("u1", "u2", "v1", "v2"):
        cost = coef[f"{name}_cost"]
        total += sum(float(unit_cost) * decisions[f"{name}[{index}]"] for index, unit_cost in enumerate(cost))
    return total + coef["u3_cost"] * decisions["u3"]


def solution_value(data, answer):
    return _value(_coefficients(data), answer["decisions"])


def extract_solution(model, ctx, data):
    coef, proportions, u1, u2, v1, v2, u3 = ctx

    def get_vector(variables):
        return np.array([max(0.0, float(var.X)) for var in variables.values()])

    path_values = np.minimum(1.0, get_vector(proportions))
    for group in coef["groups"]:
        indices = list(group)
        path_values[indices] /= float(path_values[indices].sum())
    return _pack_solution(coef, path_values, get_vector(u1), get_vector(u2), get_vector(v1), get_vector(v2), max(0.0, float(u3.X)))
