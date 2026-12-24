import math


def build_model(data):
    import gurobipy as gp
    from gurobipy import GRB

    model = gp.Model("preoperative_chemotherapy")
    drugs = tuple(data["D"])
    types = tuple(data["Q"])
    terminal = data["S"]
    states = range(terminal + 1)
    steps = range(terminal)
    scenarios = tuple(str(index) for index in range(1, data["K"] + 1))
    delay = data["tau"]
    after_delay = range(delay, terminal)
    levels = range(data["K"] + 1)
    positive_levels = range(1, data["K"] + 1)
    days = range(1, data["M"] + 1)
    meals = tuple(sorted(data["meal_indices"]))
    meal_set = set(meals)
    step_size = data["h"]
    conc_limit = data["beta_conc"]
    white_start = data["Nw0"]
    theta_neu, theta_lym = data["theta_neu"], data["theta_lym"]
    beta_neu, beta_lym = data["beta_neu"], data["beta_lym"]
    white_floor = min(beta_neu / theta_neu, beta_lym / theta_lym)
    spacing = data["Delta"]
    grid = {level: white_floor + level * spacing for level in levels}
    probability = dict(zip(scenarios, data["mu"]))
    log_initial = {(cell, scenario): math.log(data["N0_scenario"][cell][scenario])
                   for cell in types for scenario in scenarios}
    log_asymptote = {(cell, scenario): math.log(data["Ninf_scenario"][cell][scenario])
                     for cell in types for scenario in scenarios}
    common_asymptote = {cell: math.log(data["Ninf"][cell]) for cell in types}
    log_total = {scenario: math.log(math.fsum(data["N0_scenario"][cell][scenario]
                                             for cell in types)) for scenario in scenarios}
    log_surg = math.log(data["N_surg"])
    cancer_kill = {(drug, cell, state): data["eta_cancer"][drug][cell] * math.exp(
        -data["rho"][drug][cell] * (step_size * state))
        for drug in drugs for cell in types for state in steps}

    dose = model.addVars(drugs, states, name="U")
    conc = model.addVars(drugs, states, name="C")
    effective = model.addVars(drugs, states, name="E")
    use_effective = model.addVars(drugs, states, vtype=GRB.BINARY, name="Z_E")
    tumor = model.addVars(types, states, scenarios, lb=-GRB.INFINITY, name="P")
    cert = model.addVars(scenarios, vtype=GRB.BINARY, name="Z_surg")
    white = model.addVars(states, lb=max(0.0, white_floor), ub=white_start, name="N_w")
    neu = model.addVars(states, lb=max(0.0, beta_neu), name="N_neu")
    lym = model.addVars(states, lb=max(0.0, beta_lym), name="N_lym")
    grid_choice = model.addVars(after_delay, levels, vtype=GRB.BINARY, name="Z_w")
    delayed_product = model.addVars(drugs, after_delay, positive_levels, name="V")
    toxicity = model.addVars(drugs, after_delay, lb=-GRB.INFINITY, name="B")
    pills_one = model.addVars(meals, vtype=GRB.INTEGER, name="Z_1_pill")
    pills_three = model.addVars(states, vtype=GRB.INTEGER, name="Z_3_pill")
    rest = model.addVars(days, vtype=GRB.BINARY, name="Z_2_rest")

    for drug in drugs:
        model.addConstr(conc[drug, 0] == 0, name=f"conc_initial[{drug}]")
        upper = conc_limit[drug]
        for state in states:
            gap = conc[drug, state] - data["beta_eff"][drug]
            switch = use_effective[drug, state]
            model.addConstr(effective[drug, state] >= gap)
            model.addConstr(effective[drug, state] <= upper * switch)
            model.addConstr(effective[drug, state] <= gap + upper * (1 - switch))
        clearance = 1 - step_size * data["xi"][drug]
        for state in steps:
            model.addConstr(conc[drug, state + 1] == clearance * conc[drug, state]
                            + dose[drug, state] / data["V"], name=f"conc_step[{drug},{state}]")

    for cell in types:
        for scenario in scenarios:
            start = log_initial[cell, scenario]
            asymptote = log_asymptote[cell, scenario]
            model.addConstr(tumor[cell, 0, scenario] == start)
            for state in steps:
                current = tumor[cell, state, scenario]
                kill = gp.quicksum(cancer_kill[drug, cell, state] * effective[drug, state]
                                   for drug in drugs)
                model.addConstr(tumor[cell, state + 1, scenario] == current + step_size * (
                    data["Lambda"] * (asymptote - current) - kill))
            log_share = start - log_total[scenario]
            model.addConstr(tumor[cell, terminal, scenario] <= log_surg + log_share
                            + common_asymptote[cell] * (1 - cert[scenario]))
    model.addConstr(gp.quicksum(probability[scenario] * cert[scenario] for scenario in scenarios)
                    >= 1 - data["epsilon"], name="surgery_coverage")

    model.addConstr(white[0] == white_start, name="white_initial")
    for state in states:
        model.addConstr(neu[state] == theta_neu * white[state])
        model.addConstr(lym[state] == theta_lym * white[state])
    for state in steps:
        net = data["upsilon_w"] - data["nu_w"] * white[state]
        if state >= delay:
            net -= gp.quicksum(data["eta_w"][drug] * toxicity[drug, state] for drug in drugs)
        model.addConstr(white[state + 1] == white[state] + step_size * net,
                        name=f"white_step[{state}]")
    for state in after_delay:
        model.addConstr(gp.quicksum(grid_choice[state, level] for level in levels) == 1)
        center = white_floor + gp.quicksum(level * spacing * grid_choice[state, level]
                                           for level in positive_levels)
        model.addConstr(white[state] - center <= spacing / 2)
        model.addConstr(center - white[state] <= spacing / 2)
        for drug in drugs:
            lagged_conc = conc[drug, state - delay]
            upper = conc_limit[drug]
            for level in positive_levels:
                product = delayed_product[drug, state, level]
                selected = grid_choice[state, level]
                model.addConstr(product <= upper * selected)
                model.addConstr(product <= lagged_conc)
                model.addConstr(product >= lagged_conc + upper * (selected - 1))
            model.addConstr(toxicity[drug, state] == gp.quicksum(
                grid[level] * delayed_product[drug, state, level] for level in positive_levels))

    for drug in ("1", "2", "3"):
        for state in states:
            conc[drug, state].UB = conc_limit[drug]
            dose[drug, state].UB = data["beta_rate"][drug]
        for day in days:
            day_total = gp.quicksum(dose[drug, state] for state in data["day_indices"][day - 1])
            limit = data["beta_cum"][drug]
            model.addConstr(day_total <= (limit * (1 - rest[day]) if drug == "2" else limit))
    for day in days:
        last_day = min(day + data["alpha_rest"]["2"], data["M"])
        model.addConstr(gp.quicksum(1 - rest[other] for other in range(day, last_day + 1)) <= 1)
    for state in states:
        if state in meal_set:
            model.addConstr(dose["1", state] == data["alpha_pill"]["1"] * pills_one[state])
            model.addConstr(dose["3", state] == data["alpha_pill"]["3"] * pills_three[state])
        else:
            model.addConstr(dose["1", state] == 0)
            model.addConstr(dose["3", state] == 0)

    model.setObjective(gp.quicksum(tumor[cell, terminal, "1"] for cell in types), GRB.MINIMIZE)
    return model, {
        "U": dose, "C": conc, "E": effective, "Z_E": use_effective, "P": tumor,
        "Z_surg": cert, "N_w": white, "N_neu": neu, "N_lym": lym, "Z_w": grid_choice,
        "V": delayed_product, "B": toxicity, "Z_1_pill": pills_one,
        "Z_3_pill": pills_three, "Z_2_rest": rest,
    }


def solution_value(data, answer):
    tumor = answer["variables"]["P"]
    return math.fsum(tumor[cell][str(data["S"])]["1"] for cell in data["Q"])


def extract_solution(model, ctx, data):
    if not model.SolCount:
        return None
    integer_families = {"Z_E", "Z_surg", "Z_w", "Z_1_pill", "Z_3_pill", "Z_2_rest"}
    variables = {}
    for family, entries in ctx.items():
        result = variables[family] = {}
        for key, variable in entries.items():
            parts = key if isinstance(key, tuple) else (key,)
            parent = result
            for part in parts[:-1]:
                parent = parent.setdefault(str(part), {})
            value = float(variable.X)
            parent[str(parts[-1])] = int(round(value)) if family in integer_families else value
    answer = {"instance_id": data["metadata"]["instance_id"], "variables": variables}
    answer["objective_value"] = solution_value(data, answer)
    return answer
