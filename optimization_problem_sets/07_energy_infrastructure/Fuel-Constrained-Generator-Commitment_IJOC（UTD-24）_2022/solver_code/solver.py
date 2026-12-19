import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _to_int(value_in, default_value=0):
    try:
        return int(value_in)
    except (TypeError, ValueError):
        raise ValueError("Required integer value is invalid")


def _to_float(value_in, default_value=0.0):
    try:
        return float(value_in)
    except (TypeError, ValueError):
        raise ValueError("Required numeric value is invalid")


def _safe_dict(value_in):
    return value_in if isinstance(value_in, dict) else {}


def _status_name(status_code):
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.INTERRUPTED: "Interrupted",
    }
    return status_map.get(status_code, str(status_code))


def _safe_var_value(var_obj, default_value=0.0):
    try:
        value = var_obj.X
    except AttributeError:
        value = None
    if value is None:
        raise ValueError("Required numeric value is invalid")
    return float(value)


def _safe_binary_value(var_obj):
    return int(round(_safe_var_value(var_obj, 0.0)))


def _extract_default_parameters(data):
    source_data = _safe_dict(data.get("source_data"))
    base_data = _safe_dict(source_data.get("base_from_paper"))
    shared_params = _safe_dict(base_data.get("shared_generator_parameters"))
    scenario_params = _safe_dict(base_data.get("scenario_parameters"))
    return shared_params, scenario_params


def _build_periods(data, params_data, symbol_data, shared_params):
    periods = _safe_dict(data.get("sets")).get("periods", [])
    if isinstance(periods, list) and periods:
        return [_to_int(p, p) for p in periods]

    horizon = _to_int(
        symbol_data.get("T", params_data.get("T", shared_params.get("T", 0))),
        0,
    )
    if horizon <= 0:
        return []
    return list(range(1, horizon + 1))


def _get_initial_condition(initial_data, key_candidates, default_value):
    if not isinstance(initial_data, dict):
        return default_value
    for key in key_candidates:
        if key in initial_data:
            return initial_data.get(key)
    return default_value


def _extract_period_map(raw_value, periods, default_value=None, required=False, name="parameter"):
    result = {}
    if isinstance(raw_value, dict):
        for period in periods:
            if period in raw_value or str(period) in raw_value:
                result[period] = _to_float(raw_value.get(period, raw_value.get(str(period))), 0.0)
            elif required:
                raise ValueError(f"Missing value for {name}[{period}].")
            else:
                result[period] = _to_float(default_value if default_value is not None else 0.0, 0.0)
        return result

    if isinstance(raw_value, list):
        if len(raw_value) != len(periods):
            raise ValueError(f"{name} must contain exactly {len(periods)} entries.")
        for idx, period in enumerate(periods):
            result[period] = _to_float(raw_value[idx], 0.0)
        return result

    if raw_value is not None:
        scalar = _to_float(raw_value, 0.0)
        return {period: scalar for period in periods}

    if required:
        raise ValueError(f"{name} must be provided.")

    fill = _to_float(default_value if default_value is not None else 0.0, 0.0)
    return {period: fill for period in periods}


def _build_piecewise_costs(model, periods, x, period_length, spec):
    breakpoints_raw = spec.get("breakpoints_by_period", spec.get("breakpoints_MW"))
    values_raw = spec.get("values_by_period", spec.get("values"))
    if not isinstance(breakpoints_raw, dict) or not isinstance(values_raw, dict):
        raise ValueError("Piecewise-linear f_t requires per-period breakpoint and value dictionaries.")

    cost_vars = {}
    for period in periods:
        points = breakpoints_raw.get(period, breakpoints_raw.get(str(period)))
        values = values_raw.get(period, values_raw.get(str(period)))
        if not isinstance(points, list) or not isinstance(values, list) or len(points) != len(values) or len(points) < 2:
            raise ValueError(f"f_t piecewise data for period {period} is invalid.")
        x_points = [_to_float(value, 0.0) for value in points]
        y_points = [period_length * _to_float(value, 0.0) for value in values]
        cost_vars[period] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_cost_{period}")
        model.addGenConstrPWL(x[period], cost_vars[period], x_points, y_points, name=f"f_t_{period}")
    return cost_vars


def _build_generation_cost(periods, model, x, params_data, symbol_data, period_length):
    f_spec = params_data['f_t']
    if not isinstance(f_spec, dict): raise ValueError('f_t must provide exact PWL pairs')
    return _build_piecewise_costs(model, periods, x, period_length, f_spec)


def _load_input():
    if len(sys.argv) > 1:
        with open(sys.argv[1], "r", encoding="utf-8") as handle:
            return json.load(handle)

    env_path = os.environ.get("SOLVER_INPUT_JSON", "").strip()
    if env_path:
        with open(env_path, "r", encoding="utf-8") as handle:
            return json.load(handle)

    payload = sys.stdin.read().strip()
    if not payload:
        raise ValueError("No input JSON provided.")
    return json.loads(payload)


def solve(data):
    if data.get("matrix_layout")=="long_commitment":
        from commit_model import solve_commitment
        return solve_commitment(data)
    start_time = time_module.time()

    try:
        if not isinstance(data, dict):
            raise ValueError("Input data must be a dictionary.")

        params_data = data['parameters']
        required=['minimum_up_time_L','minimum_down_time_ell','C_lower','C_upper','V_ramp','V_startup_shutdown','fuel_supply_Q','c_t','xi_t','startup_cost','shutdown_cost','f_t']
        missing=[k for k in required if k not in params_data]
        if missing: raise ValueError('Missing required parameters: '+', '.join(missing))
        initial_source=dict(data.get('initial_conditions',{}))
        for key,aliases in {'y_0':['initial_on','initial_commitment','unit_on_at_t0'],'x_0':['initial_generation','generation_at_t0']}.items():
            if key not in initial_source:
                matches=[initial_source[a] for a in aliases if a in initial_source]
                if not matches: raise ValueError('Missing initial_conditions.'+key)
                if any(v!=matches[0] for v in matches): raise ValueError('Conflicting initial-condition aliases')
                initial_source[key]=matches[0]
        if 'period_length' not in data: raise ValueError('Missing period_length')
        symbol_data = _safe_dict(data.get("model_parameters_matching_original_symbols"))
        initial_data = initial_source
        shared_params, scenario_params = _extract_default_parameters(data)

        periods = _build_periods(data, params_data, symbol_data, shared_params)
        if not periods or periods != list(range(1,len(periods)+1)):
            raise ValueError('Periods must be exactly 1,...,T in order')

        l_up=int(params_data['minimum_up_time_L'])
        l_down=int(params_data['minimum_down_time_ell'])
        if l_up<1 or l_down<1 or l_up!=params_data['minimum_up_time_L'] or l_down!=params_data['minimum_down_time_ell']:
            raise ValueError('L and ell must be positive integer durations')
        c_lower = _to_float(
            symbol_data.get("C_lower", params_data.get("C_lower", shared_params.get("C_lower", 0.0))),
            0.0,
        )
        c_upper = _to_float(
            symbol_data.get("C_upper", params_data.get("C_upper", shared_params.get("C_upper", 0.0))),
            0.0,
        )
        ramp_limit = _to_float(
            symbol_data.get("V", params_data.get("V_ramp", shared_params.get("V_ramp", 0.0))),
            0.0,
        )
        startup_shutdown_ramp = _to_float(
            symbol_data.get(
                "V_bar",
                params_data.get(
                    "V_startup_shutdown",
                    shared_params.get("V_startup_shutdown", ramp_limit),
                ),
            ),
            ramp_limit,
        )
        fuel_supply = _to_float(
            symbol_data.get("Q", params_data.get("fuel_supply_Q", scenario_params.get("Q", 0.0))),
            0.0,
        )

        c_t = _extract_period_map(
            symbol_data.get("c_t", params_data.get("c_t", params_data.get("fixed_online_cost"))),
            periods,
            default_value=0.0,
            required=True, name="c_t",
        )
        xi_t = _extract_period_map(
            symbol_data.get("xi_t", params_data.get("xi_t", params_data.get("electricity_price_by_period"))),
            periods,
            default_value=0.0,
            required=True, name="xi_t",
        )
        startup_cost = _to_float(
            symbol_data.get("U_bar", params_data.get("U_bar", params_data.get("startup_cost", 0.0))),
            0.0,
        )
        shutdown_cost = _to_float(
            symbol_data.get("U_under", params_data.get("U_under", params_data.get("shutdown_cost", 0.0))),
            0.0,
        )

        initial_on=float(initial_data['y_0'])
        initial_generation=float(initial_data['x_0'])
        period_length=float(data['period_length'])
        time_limit_seconds = 3600

        model = gp.Model("fuel_constrained_unit_commitment")
        model.Params.OutputFlag = 0
        model.Params.Threads = 2
        model.Params.TimeLimit = float(time_limit_seconds)

        y = {t: model.addVar(vtype=GRB.BINARY, name=f"y_{t}") for t in periods}
        u = {t: model.addVar(vtype=GRB.BINARY, name=f"u_{t}") for t in periods}
        x = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_{t}") for t in periods}
        generation_cost = _build_generation_cost(periods, model, x, params_data, symbol_data, period_length)

        objective = gp.quicksum(
            generation_cost[t]
            + c_t[t] * y[t]
            + startup_cost * u[t]
            + shutdown_cost * ((initial_on if idx == 0 else y[periods[idx - 1]]) - y[t] + u[t])
            - xi_t[t] * x[t]
            for idx, t in enumerate(periods)
        )
        model.setObjective(objective, GRB.MINIMIZE)

        for idx, t in enumerate(periods):
            prev_y = initial_on if idx == 0 else y[periods[idx - 1]]
            prev_x = initial_generation if idx == 0 else x[periods[idx - 1]]

            model.addConstr(y[t] - prev_y - u[t] <= 0.0, name=f"1d_{t}")
            model.addConstr(x[t] >= c_lower * y[t], name=f"1e_{t}")
            model.addConstr(x[t] <= c_upper * y[t], name=f"1f_{t}")
            model.addConstr(
                x[t] - prev_x <= ramp_limit * prev_y + startup_shutdown_ramp * (1 - prev_y),
                name=f"1g_{t}",
            )
            model.addConstr(
                prev_x - x[t] <= ramp_limit * y[t] + startup_shutdown_ramp * (1 - y[t]),
                name=f"1h_{t}",
            )

        for idx, t in enumerate(periods):
            start_idx = max(0, idx - l_up + 1)
            relevant_periods = periods[start_idx: idx + 1]
            model.addConstr(
                gp.quicksum(u[k] for k in relevant_periods) <= y[t],
                name=f"1b_{t}",
            )

        for idx, t in enumerate(periods):
            reference_idx = idx - l_down
            reference_y = initial_on if reference_idx < 0 else y[periods[reference_idx]]
            relevant_periods = periods[max(0, idx - l_down + 1): idx + 1]
            model.addConstr(
                gp.quicksum(u[k] for k in relevant_periods) <= 1 - reference_y,
                name=f"1c_{t}",
            )

        model.addConstr(
            gp.quicksum(x[t] for t in periods) <= fuel_supply,
            name="1i",
        )

        checked_optimize(model)

        status_text = _status_name(model.Status)
        objective_value = float(model.ObjVal) if model.SolCount > 0 else None

        if model.SolCount == 0:
            return {'status':status_text,'objective_value':None,'variables':{},'solve_time':time_module.time()-start_time}
        generation_by_period = {str(t): _safe_var_value(x[t], 0.0) for t in periods}
        commitment_by_period = {str(t): _safe_binary_value(y[t]) for t in periods}
        startup_by_period = {str(t): _safe_binary_value(u[t]) for t in periods}
        shutdown_by_period = {}
        for idx, t in enumerate(periods):
            prev_on = initial_on if idx == 0 else commitment_by_period[str(periods[idx - 1])]
            shutdown_by_period[str(t)] = int(round(prev_on - commitment_by_period[str(t)] + startup_by_period[str(t)]))

        total_generation = sum(generation_by_period[str(t)] for t in periods)

        result = {
            "status": status_text,
            "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
            "decision_values": {v.VarName:v.X for v in model.getVars()},
            "objective_value": objective_value,
            "solve_time": round(time_module.time() - start_time, 4),
            "periods": periods,
            "variables": {
                "x_t": generation_by_period,
                "y_t": commitment_by_period,
                "u_t": startup_by_period,
            },
            "derived_variables": {
                "shutdown_indicator": shutdown_by_period,
            },
            "totals": {
                "total_generation": total_generation,
                "total_fuel_used": total_generation,
                "fuel_supply": fuel_supply,
            },
            "model_metadata": {
                "objective_sense": "minimize",
                "problem": data.get("problem", "fuel-constrained unit commitment"),
            },
        }

        if status_text not in {"Optimal", "TimeLimit"}:
            result["error"] = f"Solver finished with status {status_text}"
        return result

    except Exception as exc:
        return {
            "status": "Error",
            "objective_value": None,
            "error": str(exc),
            "solve_time": round(time_module.time() - start_time, 4),
        }


def main():
    try:
        data = _load_input()
        result = solve(data)
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except Exception as exc:
        print(
            json.dumps(
                {
                    "status": "Error",
                    "objective_value": None,
                    "error": str(exc),
                    "solve_time": 0.0,
                },
                ensure_ascii=False,
                indent=2,
            )
        )


if __name__ == "__main__":
    main()
