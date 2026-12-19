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
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj


def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj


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
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


def _normalize_arc_list(values, field_name):
    if not isinstance(values, list):
        raise ValueError(f"{field_name} must be a list of arcs.")
    arcs = []
    seen = set()
    for arc in values:
        if not isinstance(arc, (list, tuple)) or len(arc) != 2:
            raise ValueError(f"Each element of {field_name} must be a length-2 arc.")
        normalized = (arc[0], arc[1])
        if normalized not in seen:
            seen.add(normalized)
            arcs.append(normalized)
    return arcs


def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}

def _solve(data):
    start_time = time_module.time()

    N_S = _require_list(data, "N_S")
    N_T = data["N_T"]
    if not isinstance(N_T,list): raise ValueError("N_T must be a list")
    N_D = _require_list(data, "N_D")
    commodities = _require_list(data, "K")
    nutrients = _require_list(data, "L")
    # Fixed (6a) has full Cartesian index sets, not optional sparse arc lists.
    A_proc = [(i,j) for i in N_S for j in N_T+N_D]
    A_trans = [(i,j) for i in N_S+N_T for j in N_T+N_D]
    if 'salt' not in commodities or 'sugar' not in commodities:
        raise ValueError('Fixed (6e)-(6f) require identified salt and sugar commodities at quantities 5 and 20; legacy k1/k2/... have no such mapping. Do not use arbitrary fixed_x values.')
    p_proc = _require_dict(data, "p_P")
    p_trans = _require_dict(data, "p_T")
    d_i = _require_dict(data, "d_i")
    nutval = _require_dict(data, "Nutval")
    nutreq = _require_dict(data, "Nutreq")
    fixed_x = {"salt":5.0,"sugar":20.0}
    hidden_layers = _require_list(data, "hidden_layers")
    neurons_by_layer = _require_dict(data, "R_hidden")
    weights_hidden = _require_dict(data, "W_hidden")
    biases_hidden = _require_dict(data, "b_hidden")
    lower_hidden = _require_dict(data, "L_hidden")
    upper_hidden = _require_dict(data, "U_hidden")
    output_weights = _require_dict(data, "output_weights")

    gamma = float(data["gamma"])
    days = float(data["days"])
    threshold = float(data["t"])
    output_bias = float(data["output_bias"])
    if days <= 0.0:
        raise ValueError("days must be positive.")

    all_arcs = []
    seen_arcs = set()
    for arc in A_proc + A_trans:
        if arc not in seen_arcs:
            seen_arcs.add(arc)
            all_arcs.append(arc)

    if not all_arcs:
        raise ValueError("At least one flow arc must be provided through A_proc or A_trans.")

    model = _new_model("Food_Basket_With_ReLU_Predictor")
    model.ModelSense = GRB.MINIMIZE

    x = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_{k}") for k in commodities}
    y = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="y")
    F = {
        (i, j, k): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"F_{i}_{j}_{k}")
        for (i, j) in all_arcs
        for k in commodities
    }

    s = {}
    a = {}
    delta = {}

    previous_layer_neurons = commodities
    previous_layer_id = None
    for layer in hidden_layers:
        neurons = _lookup(neurons_by_layer, layer, "R_hidden")
        if not isinstance(neurons, list) or not neurons:
            raise ValueError(f"R_hidden[{layer!r}] must be a non-empty list.")
        for neuron in neurons:
            s[(layer, neuron)] = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"s_{layer}_{neuron}")
            a[(layer, neuron)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"a_{layer}_{neuron}")
            delta[(layer, neuron)] = model.addVar(vtype=GRB.BINARY, name=f"delta_{layer}_{neuron}")

            lower_bound = float(_dig(lower_hidden, [layer, neuron], "L_hidden"))
            upper_bound = float(_dig(upper_hidden, [layer, neuron], "U_hidden"))
            if lower_bound > upper_bound: raise ValueError('Invalid pre-activation bounds')
            s[(layer,neuron)].LB = lower_bound
            s[(layer,neuron)].UB = upper_bound
            affine_expr = gp.quicksum(
                float(_dig(weights_hidden, [layer, neuron, source], "W_hidden"))
                * (x[source] if previous_layer_id is None else a[(previous_layer_id, source)])
                for source in previous_layer_neurons
            ) + float(_dig(biases_hidden, [layer, neuron], "b_hidden"))

            model.addConstr(s[(layer, neuron)] == affine_expr, name=f"relu_affine_{layer}_{neuron}")
            model.addConstr(a[(layer, neuron)] >= s[(layer, neuron)], name=f"relu_lb1_{layer}_{neuron}")
            model.addConstr(
                a[(layer, neuron)] <= s[(layer, neuron)] - lower_bound * (1.0 - delta[(layer, neuron)]),
                name=f"relu_ub1_{layer}_{neuron}",
            )
            model.addConstr(
                a[(layer, neuron)] <= upper_bound * delta[(layer, neuron)],
                name=f"relu_ub2_{layer}_{neuron}",
            )
            model.addConstr(a[(layer, neuron)] >= 0.0, name=f"relu_nonneg_{layer}_{neuron}")
        previous_layer_neurons = neurons
        previous_layer_id = layer

    final_layer = hidden_layers[-1]
    model.addConstr(
        y
        == gp.quicksum(
            float(_lookup(output_weights, neuron, "output_weights")) * a[(final_layer, neuron)]
            for neuron in _lookup(neurons_by_layer, final_layer, "R_hidden")
        )
        + output_bias,
        name="output_layer",
    )

    model.setObjective(
        gp.quicksum(
            float(_dig(p_proc, [i, k], "p_P")) * F[(i, j, k)]
            for (i, j) in A_proc
            for k in commodities
        )
        + gp.quicksum(
            float(_dig(p_trans, [i, j, k], "p_T")) * F[(i, j, k)]
            for (i, j) in all_arcs
            for k in commodities
        )
    )

    for node in N_T:
        outgoing_t = [(i, j) for (i, j) in all_arcs if i == node]
        incoming_t = [(i, j) for (i, j) in all_arcs if j == node]
        for k in commodities:
            model.addConstr(
                gp.quicksum(F[(i, j, k)] for (i, j) in outgoing_t)
                == gp.quicksum(F[(i, j, k)] for (i, j) in incoming_t),
                name=f"flow_balance_{node}_{k}",
            )

    for demand_node in N_D:
        incoming = [(i, j) for (i, j) in all_arcs if j == demand_node and i in N_S + N_T]
        for k in commodities:
            model.addConstr(
                gp.quicksum(gamma * F[(i, j, k)] for (i, j) in incoming)
                == float(_lookup(d_i, demand_node, "d_i")) * x[k] * days,
                name=f"demand_link_{demand_node}_{k}",
            )

    for nutrient in nutrients:
        model.addConstr(
            gp.quicksum(float(_dig(nutval, [k, nutrient], "Nutval")) * x[k] for k in commodities)
            >= float(_lookup(nutreq, nutrient, "Nutreq")),
            name=f"nutrient_{nutrient}",
        )

    if isinstance(fixed_x, dict):
        for commodity, value in fixed_x.items():
            if commodity not in x:
                raise KeyError(f"fixed_x references unknown commodity {commodity!r}.")
            model.addConstr(x[commodity] == float(value), name=f"fixed_x_{commodity}")

    model.addConstr(y >= threshold, name="predictor_threshold")

    for k in commodities:
        model.addConstr(x[k] <= data['food_upper_g'][k],name='food_upper_'+str(k))
    predictor = data['repair_provenance']['learned_predictor']
    category_upper = data.get('category_upper_g', predictor['category_upper_g'])
    category_lower = data.get('category_lower_g', predictor.get('category_lower_g'))
    if category_lower is None:
        raise ValueError("The mathematical model requires category lower bounds L_g; category_lower_g is missing. No zero bound is assumed.")
    if len(category_lower) != len(category_upper):
        raise ValueError("Category lower/upper bounds must have matching lengths")
    if any(data['food_category'][k] not in range(len(category_upper)) and not (k in ('salt', 'sugar') and data['food_category'][k] is None) for k in commodities):
        raise ValueError("Every food category must have lower and upper bounds")
    for cat in range(len(category_upper)):
        if category_lower[cat] > category_upper[cat]:
            raise ValueError("Category lower bound exceeds upper bound")
        total_category = gp.quicksum(x[k] for k in commodities if data['food_category'][k] == cat)
        model.addConstr(total_category <= category_upper[cat], name='category_bound_'+str(cat))
        model.addConstr(total_category >= category_lower[cat], name='category_lower_'+str(cat))
    for i in N_S:
        for k in commodities:
            model.addConstr(gp.quicksum(F[i,j,k] for j in N_T+N_D)<=data['procurement_capacity_tonnes'][i][k],name='stock_'+str(i)+'_'+str(k))
    for i,j in all_arcs:
        model.addConstr(gp.quicksum(F[i,j,k] for k in commodities)<=data['transport_capacity_tonnes'][i][j],name='transport_'+str(i)+'_'+str(j))
    model.Params.FeasibilityTol=1e-8
    model.Params.IntFeasTol=1e-9
    model.Params.TimeLimit=3600
    model.Params.Threads=2
    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "validation": getattr(model, "_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_k": {str(k): (x[k].X if has_solution else None) for k in commodities},
        "y": y.X if has_solution else None,
        "F_ijk": {
            f"{i},{j},{k}": (F[(i, j, k)].X if has_solution else None)
            for (i, j) in all_arcs
            for k in commodities
        },
        "a_hidden": {
            f"{layer},{neuron}": (a[(layer, neuron)].X if has_solution else None)
            for (layer, neuron) in a
        },
        "s_hidden": {
            f"{layer},{neuron}": (s[(layer, neuron)].X if has_solution else None)
            for (layer, neuron) in s
        },
        "delta_hidden": {
            f"{layer},{neuron}": (delta[(layer, neuron)].X if has_solution else None)
            for (layer, neuron) in delta
        },
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))




def solve(data):
    if data.get("delivery_communities"):
        from food_districts import solve_food
        return solve_food(data)[1]
    result=_solve(data)
    if result.get('objective') is None:return result
    x=result['x_k'];flow=result['F_ijk'];N_S=data['N_S'];N_T=data['N_T'];N_D=data['N_D'];K=data['K']
    def f(i,j,k):return flow.get(f'{i},{j},{k}',0.0)
    residuals=[]
    for i in N_T:
        for k in K:residuals.append(abs(sum(f(i,j,k) for j in N_T+N_D)-sum(f(j,i,k) for j in N_S+N_T)))
    for i in N_D:
        for k in K:residuals.append(abs(sum(f(j,i,k) for j in N_S+N_T)*data['gamma']-data['d_i'][i]*data['days']*x[k])/data['gamma'])
    for l in data['L']:residuals.append(max(0,data['Nutreq'][l]-sum(data['Nutval'][k][l]*x[k] for k in K)))
    for i in N_S:
        for k in K:residuals.append(max(0,sum(f(i,j,k) for j in N_T+N_D)-data['procurement_capacity_tonnes'][i][k]))
    for i in N_S+N_T:
        for j in N_T+N_D:residuals.append(max(0,sum(f(i,j,k) for k in K)-data['transport_capacity_tonnes'][i][j]))
    values=x
    for h in data['hidden_layers']:
        hs=str(h);values={n:max(0,sum(data['W_hidden'][hs][n][src]*value for src,value in values.items())+data['b_hidden'][hs][n]) for n in data['R_hidden'][hs]}
    score=data['output_bias']+sum(data['output_weights'][n]*values[n] for n in values)
    residuals.extend([abs(score-result['y']),max(0,data['t']-score),abs(x['salt']-5),abs(x['sugar']-20)])
    obj=sum(data['p_P'][i][k]*f(i,j,k) for i in N_S for j in N_T+N_D for k in K)+sum(data['p_T'][i][j][k]*f(i,j,k) for i in N_S+N_T for j in N_T+N_D for k in K)
    result['business_validation']={'passed':max(residuals,default=0)<1e-5 and abs(obj-result['objective'])<1e-4,'max_residual':max(residuals,default=0),'objective_error':abs(obj-result['objective']),'purchased_tonnes':sum(f(i,j,k) for i in N_S for j in N_T+N_D for k in K),'delivered_tonnes':sum(f(i,j,k) for i in N_S+N_T for j in N_D for k in K),'score_from_forward_pass':score,'checks':['all-network conservation','finite procurement','finite transport','nutrient sufficiency','salt and sugar amounts','independent ReLU forward pass','objective from flows']}
    result['validation']['passed']=result['validation']['passed'] and result['business_validation']['passed']
    return result


if __name__ == "__main__":
    main()
