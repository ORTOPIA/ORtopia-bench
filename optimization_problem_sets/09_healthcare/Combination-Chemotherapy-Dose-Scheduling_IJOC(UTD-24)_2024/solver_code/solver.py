#!/usr/bin/env python3
"""Complete MILP (17), literal authors' WBC approximation (13), Appendix A.
No physical-product correction, scenario reduction, or extra stability rows.
"""
import argparse
import json
import math
import time
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB


def require(condition, message):
    if not condition:
        raise ValueError(message)


def field(data, path):
    value = data
    for part in path.split('.'):
        require(isinstance(value, dict) and part in value, 'Missing required field: ' + path)
        value = value[part]
    return value


def number(value, path, lower=None, strict=False, upper=None):
    require(type(value) in (int, float), path + ' must be a number (not boolean)')
    require(math.isfinite(value), path + ' must be finite')
    if lower is not None:
        require(value > lower if strict else value >= lower, path + ' has invalid lower-domain value')
    if upper is not None:
        require(value <= upper, path + ' exceeds its domain')
    return value


def integer(value, path, lower=None):
    require(type(value) is int, path + ' must be an integer')
    if lower is not None:
        require(value >= lower, path + ' is below its minimum')
    return value


def array(value, path, length=None):
    require(isinstance(value, list), path + ' must be an array')
    if length is not None:
        require(len(value) == length, path + ': incorrect length; expected ' + str(length))
    return value


def keys(value, expected, path):
    require(isinstance(value, dict), path + ' must be an object')
    require(set(value) == set(expected), path + ': expected exactly keys ' + repr(list(expected)))


def close(actual, expected, path):
    number(actual, path)
    number(expected, 'computed ' + path)
    require(math.isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-12),
            path + ': inconsistent derived value; expected ' + repr(expected))


def validate(data):
    require(isinstance(data, dict), 'Instance must be a JSON object')
    required = '''metadata S h T derived K D Q V xi Lambda eta_cancer rho N0_scenario
    Ninf_scenario Ninf pi mu epsilon N_surg upsilon_w nu_w eta_w Nw0 tau t_w
    beta_conc beta_eff beta_neu beta_lym theta_neu theta_lym Delta beta_rate beta_cum
    alpha_pill alpha_rest M day_indices meal_indices'''.split()
    for name in required:
        field(data, name)
    for name in ('t', 'P_surg', 'Pinf', 'beta_w'):
        field(data, 'derived.' + name)
    md = data['metadata']
    require(isinstance(md, dict), 'metadata must be an object')
    for name in ('instance_id', 'size', 'scale', 'seed', 'generator'):
        field(data, 'metadata.' + name)
    for name in ('instance_id', 'size', 'generator'):
        require(isinstance(md[name], str), 'metadata.' + name + ' must be a string')
    require(md['size'] in ('small', 'medium', 'large'), 'Invalid metadata.size')
    integer(md['scale'], 'metadata.scale', 1)
    integer(md['seed'], 'metadata.seed')
    S = integer(data['S'], 'S', 1)
    K = integer(data['K'], 'K', 1)
    M = integer(data['M'], 'M', 1)
    tau = integer(data['tau'], 'tau', 0)
    require(tau <= S, 'tau must not exceed S: the written pre-delay range must stay inside the state horizon')
    h = number(data['h'], 'h', 0, True)
    number(data['V'], 'V', 0, True)
    number(data['Delta'], 'Delta', 0, True)
    number(data['Nw0'], 'Nw0', 0, True)
    number(data['N_surg'], 'N_surg', 0, True)
    number(data['epsilon'], 'epsilon', 0, upper=1)
    for name in ('Lambda', 'upsilon_w', 'nu_w', 'beta_neu', 'beta_lym'):
        number(data[name], name)
    for name in ('theta_neu', 'theta_lym'):
        number(data[name], name, 0, True, 1)
    number(data['t_w'], 't_w', 0)
    # tau is the explicitly supplied discrete delay. No unpublished rounding rule is inferred from t_w.
    close(data['T'], S * h, 'T')
    t = [s * h for s in range(S + 1)]
    array(data['derived']['t'], 'derived.t', S + 1)
    for s in range(S + 1):
        close(data['derived']['t'][s], t[s], 'derived.t[' + str(s) + ']')
    D = array(data['D'], 'D')
    require(len(D) == len(set(D)) and all(isinstance(d, str) and d for d in D), 'D requires distinct string labels')
    require({'1', '2', '3'} <= set(D), 'Selected Appendix A requires drugs 1,2,3; additional drugs use only the core rows')
    Q = array(data['Q'], 'Q')
    require(len(Q) > 0 and all(isinstance(q, str) and q for q in Q), 'Q must contain nonempty string labels')
    require(len(set(Q)) == len(Q), 'Q labels must be distinct')
    scenario_keys = [str(k) for k in range(1, K + 1)]
    for name in ('xi', 'eta_w', 'beta_conc', 'beta_eff', 'beta_rate', 'beta_cum'):
        labels = ['1', '2', '3'] if name in ('beta_rate', 'beta_cum') else D
        keys(data[name], labels, name)
        for d in labels:
            number(data[name][d], name + '[' + d + ']',
                   0 if name in ('beta_conc', 'beta_rate', 'beta_cum') else None)
    for name in ('eta_cancer', 'rho'):
        keys(data[name], D, name)
        for d in D:
            keys(data[name][d], Q, name + '[' + d + ']')
            for q in Q:
                number(data[name][d][q], name + '[' + d + '][' + q + ']',
                       0 if name == 'eta_cancer' else None)
    for name in ('N0_scenario', 'Ninf_scenario'):
        keys(data[name], Q, name)
        for q in Q:
            keys(data[name][q], scenario_keys, name + '[' + q + ']')
            for k in scenario_keys:
                number(data[name][q][k], name + '[' + q + '][' + k + ']', 0, True)
    keys(data['Ninf'], Q, 'Ninf')
    keys(data['derived']['Pinf'], Q, 'derived.Pinf')
    pinf = {}
    for q in Q:
        number(data['Ninf'][q], 'Ninf[' + q + ']', 0, True)
        pinf[q] = math.log(data['Ninf'][q])
        close(data['derived']['Pinf'][q], pinf[q], 'derived.Pinf[' + q + ']')
    psurg = math.log(data['N_surg'])
    close(data['derived']['P_surg'], psurg, 'derived.P_surg')
    bw = min(data['beta_neu'] / data['theta_neu'], data['beta_lym'] / data['theta_lym'])
    number(bw, 'computed beta_w', 0)
    close(data['derived']['beta_w'], bw, 'derived.beta_w')
    # Nw0 is independent of grid endpoint; feasibility follows from the actual (13) rows.
    array(data['mu'], 'mu', K)
    for k, value in enumerate(data['mu']):
        number(value, 'mu[' + str(k) + ']', 0, upper=1)
        require(data['mu'][0] >= value, 'Scenario 1 must be most likely')
    close(math.fsum(data['mu']), 1.0, 'sum(mu)')
    array(data['pi'], 'pi', K)
    for k, row in enumerate(data['pi']):
        array(row, 'pi[' + str(k) + ']', len(Q))
        for j, value in enumerate(row):
            number(value, 'pi[' + str(k) + '][' + str(j) + ']', 0)
    require(len({tuple(row) for row in data['pi']}) == K, 'pi support vectors must be distinct')
    keys(data['alpha_pill'], ['1', '3'], 'alpha_pill')
    for d in ('1', '3'):
        number(data['alpha_pill'][d], 'alpha_pill[' + d + ']', 0, True)
    keys(data['alpha_rest'], ['2'], 'alpha_rest')
    integer(data['alpha_rest']['2'], 'alpha_rest[2]', 0)
    days = array(data['day_indices'], 'day_indices', M)
    flattened = []
    for m, day in enumerate(days):
        array(day, 'day_indices[' + str(m) + ']')
        require(len(day) > 0, 'Every day in the stated partition must be nonempty')
        for s in day:
            integer(s, 'day index', 0)
            require(s <= S, 'Day index exceeds S')
        flattened.extend(day)
    require(sorted(flattened) == list(range(S + 1)), 'day_indices must partition all administration indices 0,...,S exactly once')
    meals = array(data['meal_indices'], 'meal_indices')
    for s in meals:
        integer(s, 'meal index', 0)
        require(s <= S, 'Meal index exceeds S')
    require(len(set(meals)) == len(meals), 'meal_indices must be distinct')
    # Explicit sets are authoritative; the synthetic generator chooses three meal points per day.
    # Explicit input sets are authoritative. No inferred clock-time partition or
    # generator sampling ranges are added to the optimization problem.
    log0 = {(q, k): math.log(data['N0_scenario'][q][str(k)]) for q in Q for k in range(1, K + 1)}
    loginf = {(q, k): math.log(data['Ninf_scenario'][q][str(k)]) for q in Q for k in range(1, K + 1)}
    share = {}
    for k in range(1, K + 1):
        # log-sum-exp is the exact log(sum N0) identity and avoids overflow.
        largest = max(log0[q, k] for q in Q)
        logtotal = largest + math.log(math.fsum(math.exp(log0[q, k] - largest) for q in Q))
        for q in Q:
            share[q, k] = log0[q, k] - logtotal
    g = {}
    for d in D:
        for q in Q:
            for s in range(S):
                exponent = -data['rho'][d][q] * t[s]
                number(exponent, 'decay exponent')
                decay = math.exp(exponent)
                number(decay, 'evaluated decay exponential')
                g[d, q, s] = data['eta_cancer'][d][q] * decay
                number(g[d, q, s], 'evaluated cancer kill coefficient')
    # Check all further combined coefficients before any Gurobi construction.
    computed = [1 / data['V'], 1 - h * data['Lambda'], h * data['upsilon_w'],
                1 - h * data['nu_w']]
    computed += [1 - h * data['xi'][d] for d in D]
    computed += [h * data['eta_w'][d] for d in D]
    computed += [h * value for value in g.values()]
    computed += [h * data['Lambda'] * value for value in loginf.values()]
    computed += [bw + j * data['Delta'] for j in range(K + 1)]
    computed += [psurg + share[q, k] + pinf[q] for q in Q for k in range(1, K + 1)]
    for value in computed:
        number(value, 'computed model coefficient')
    return {'t': t, 'Pinf': pinf, 'P_surg': psurg, 'beta_w': bw,
            'log0': log0, 'loginf': loginf, 'share': share, 'g': g}


def build(a, c, model):
    D, Q, S, K, M = a['D'], a['Q'], a['S'], a['K'], a['M']
    h, tau = a['h'], a['tau']
    states, transitions = range(S + 1), range(S)
    scenarios = range(1, K + 1)
    grid_levels, positive_grid_levels = range(K + 1), range(1, K + 1)
    post_delay, days = range(tau, S), range(1, M + 1)
    meals = a['meal_indices']
    inf = GRB.INFINITY
    U = model.addVars(D, states, lb=0, ub={(d, s): a['beta_rate'][d] if d in ('1', '2', '3') else inf for d in D for s in states}, name='U')
    C = model.addVars(D, states, lb=0, ub={(d, s): a['beta_conc'][d] for d in D for s in states}, name='C')
    E = model.addVars(D, states, lb=0, ub={(d, s): a['beta_conc'][d] for d in D for s in states}, name='E')
    ZE = model.addVars(D, states, vtype=GRB.BINARY, name='Z_E')
    P = model.addVars(Q, states, scenarios, lb=-inf, name='P')
    ZS = model.addVars(scenarios, vtype=GRB.BINARY, name='Z_surg')
    NW = model.addVars(states, lb=max(0, c['beta_w']), ub=a['Nw0'], name='NW')
    NN = model.addVars(states, lb=max(0, a['beta_neu']), name='N_neu')
    NL = model.addVars(states, lb=max(0, a['beta_lym']), name='N_lym')
    B = model.addVars(D, post_delay, lb=-inf, name='B')
    V = model.addVars(D, post_delay, positive_grid_levels, lb=0,
                      ub={(d, s, j): a['beta_conc'][d] for d in D for s in post_delay for j in positive_grid_levels}, name='V')
    # Page-7 prose includes zero; printed (13j) only states positive levels.
    ZW = model.addVars(post_delay, grid_levels, vtype=GRB.BINARY, name='Z_w')
    Z1 = model.addVars(meals, vtype=GRB.INTEGER, lb=0, ub=inf, name='Z_1_pill')
    Z2 = model.addVars(days, vtype=GRB.BINARY, name='Z_2_rest')
    Z3 = model.addVars(states, vtype=GRB.INTEGER, lb=0, ub=inf, name='Z_3_pill')
    model.setObjective(gp.quicksum(P[q, S, 1] for q in Q), GRB.MINIMIZE)
    for d in D:
        model.addConstr(C[d, 0] == 0, name='17c_initial_C[' + d + ']')
        for s in transitions:
            model.addConstr(C[d, s + 1] == (1 - h * a['xi'][d]) * C[d, s] + U[d, s] / a['V'], name=f'17b_C_transition[{d},{s}]')
        for s in states:
            model.addConstr(E[d, s] >= C[d, s] - a['beta_eff'][d], name=f'10b_E_threshold[{d},{s}]')
            model.addConstr(E[d, s] <= a['beta_conc'][d] * ZE[d, s], name=f'10c_E_selector[{d},{s}]')
            model.addConstr(E[d, s] <= C[d, s] - a['beta_eff'][d] + a['beta_conc'][d] * (1 - ZE[d, s]), name=f'10d_E_complement[{d},{s}]')
    for q in Q:
        for k in scenarios:
            model.addConstr(P[q, 0, k] == c['log0'][q, k], name=f'17e_initial_P[{q},{k}]')
            for s in transitions:
                model.addConstr(P[q, s + 1, k] == P[q, s, k] + h * (a['Lambda'] * (c['loginf'][q, k] - P[q, s, k]) - gp.quicksum(c['g'][d, q, s] * E[d, s] for d in D)), name=f'17d_P_transition[{q},{s},{k}]')
            model.addConstr(P[q, S, k] <= c['P_surg'] + c['share'][q, k] + c['Pinf'][q] * (1 - ZS[k]), name=f'17g_surgery[{q},{k}]')
    model.addConstr(gp.quicksum(a['mu'][k - 1] * ZS[k] for k in scenarios) >= 1 - a['epsilon'], name='17h_probability_coverage')
    model.addConstr(NW[0] == a['Nw0'], name='WBC_initial_input')
    for s in range(tau):
        model.addConstr(NW[s + 1] == NW[s] + h * (a['upsilon_w'] - a['nu_w'] * NW[s]), name=f'WBC_pre_delay[{s}]')
    for s in post_delay:
        model.addConstr(NW[s + 1] == NW[s] + h * (a['upsilon_w'] - a['nu_w'] * NW[s] - gp.quicksum(a['eta_w'][d] * B[d, s] for d in D)), name=f'13a_WBC_post_delay[{s}]')
        center = c['beta_w'] + gp.quicksum(j * a['Delta'] * ZW[s, j] for j in positive_grid_levels)
        model.addConstr(NW[s] - center <= a['Delta'] / 2, name=f'13b_grid_upper[{s}]')
        model.addConstr(-NW[s] + center <= a['Delta'] / 2, name=f'13c_grid_lower[{s}]')
        model.addConstr(gp.quicksum(ZW[s, j] for j in grid_levels) == 1, name=f'13d_grid_one_hot[{s}]')
        for d in D:
            # Deliberately no level-zero term in the authors' approximation.
            model.addConstr(B[d, s] == gp.quicksum((c['beta_w'] + j * a['Delta']) * V[d, s, j] for j in positive_grid_levels), name=f'13e_B_definition[{d},{s}]')
            for j in positive_grid_levels:
                model.addConstr(V[d, s, j] <= a['beta_conc'][d] * ZW[s, j], name=f'13f_V_selector[{d},{s},{j}]')
                model.addConstr(V[d, s, j] <= C[d, s - tau], name=f'13g_V_concentration[{d},{s},{j}]')
                model.addConstr(V[d, s, j] >= C[d, s - tau] + a['beta_conc'][d] * (ZW[s, j] - 1), name=f'13h_V_lower[{d},{s},{j}]')
    for s in states:
        model.addConstr(NN[s] == a['theta_neu'] * NW[s], name=f'neutrophil_fraction[{s}]')
        model.addConstr(NL[s] == a['theta_lym'] * NW[s], name=f'lymphocyte_fraction[{s}]')
    for d, pills in (('1', Z1), ('3', Z3)):
        for s in states:
            if s in pills and s in meals:
                model.addConstr(U[d, s] == a['alpha_pill'][d] * pills[s], name=f'A{d}_pill_mass[{s}]')
            else:
                model.addConstr(U[d, s] == 0, name=f'A{d}_outside_meals[{s}]')
        for m in days:
            model.addConstr(gp.quicksum(U[d, s] for s in a['day_indices'][m - 1]) <= a['beta_cum'][d], name=f'A{d}_daily_cap[{m}]')
    for m in days:
        model.addConstr(gp.quicksum(U['2', s] for s in a['day_indices'][m - 1]) <= a['beta_cum']['2'] * (1 - Z2[m]), name=f'A2_rest_daily_cap[{m}]')
        endpoint = min(a['alpha_rest']['2'], M - m)
        model.addConstr(gp.quicksum(1 - Z2[m + ell] for ell in range(endpoint + 1)) <= 1, name=f'A2_inclusive_rest_window[{m}]')
    model.update()
    return {'U': U, 'C': C, 'E': E, 'Z_E': ZE, 'P': P, 'Z_surg': ZS,
            'NW': NW, 'N_neu': NN, 'N_lym': NL, 'B': B, 'V': V, 'Z_w': ZW,
            'Z_1_pill': Z1, 'Z_2_rest': Z2, 'Z_3_pill': Z3}


def build_core(a, c, model):
    D, Q, S, K, M = a['D'], a['Q'], a['S'], a['K'], a['M']
    h, tau = a['h'], a['tau']
    states, transitions = range(S + 1), range(S)
    scenarios = range(1, K + 1)
    grid_levels, positive_grid_levels = range(K + 1), range(1, K + 1)
    post_delay, days = range(tau, S), range(1, M + 1)
    meals = a['meal_indices']
    inf = GRB.INFINITY
    U = model.addVars(D, states, lb=0, ub={(d, s): a['beta_rate'][d] if d in ('1', '2', '3') else inf for d in D for s in states}, name='U')
    C = model.addVars(D, states, lb=0, ub={(d, s): a['beta_conc'][d] for d in D for s in states}, name='C')
    E = model.addVars(D, states, lb=0, ub={(d, s): a['beta_conc'][d] for d in D for s in states}, name='E')
    ZE = model.addVars(D, states, vtype=GRB.BINARY, name='Z_E')
    ZS = model.addVars(scenarios, vtype=GRB.BINARY, name='Z_surg')
    NW = model.addVars(states, lb=max(0, c['beta_w']), ub=a['Nw0'], name='NW')
    NN = model.addVars(states, lb=max(0, a['beta_neu']), name='N_neu')
    NL = model.addVars(states, lb=max(0, a['beta_lym']), name='N_lym')
    B = model.addVars(D, post_delay, lb=-inf, name='B')
    V = model.addVars(D, post_delay, positive_grid_levels, lb=0,
                      ub={(d, s, j): a['beta_conc'][d] for d in D for s in post_delay for j in positive_grid_levels}, name='V')
    # Page-7 prose includes zero; printed (13j) only states positive levels.
    ZW = model.addVars(post_delay, grid_levels, vtype=GRB.BINARY, name='Z_w')
    Z1 = model.addVars(meals, vtype=GRB.INTEGER, lb=0, ub=inf, name='Z_1_pill')
    Z2 = model.addVars(days, vtype=GRB.BINARY, name='Z_2_rest')
    Z3 = model.addVars(states, vtype=GRB.INTEGER, lb=0, ub=inf, name='Z_3_pill')
    for d in D:
        model.addConstr(C[d, 0] == 0, name='17c_initial_C[' + d + ']')
        for s in transitions:
            model.addConstr(C[d, s + 1] == (1 - h * a['xi'][d]) * C[d, s] + U[d, s] / a['V'], name=f'17b_C_transition[{d},{s}]')
        for s in states:
            model.addConstr(E[d, s] >= C[d, s] - a['beta_eff'][d], name=f'10b_E_threshold[{d},{s}]')
            model.addConstr(E[d, s] <= a['beta_conc'][d] * ZE[d, s], name=f'10c_E_selector[{d},{s}]')
            model.addConstr(E[d, s] <= C[d, s] - a['beta_eff'][d] + a['beta_conc'][d] * (1 - ZE[d, s]), name=f'10d_E_complement[{d},{s}]')
    model.addConstr(gp.quicksum(a['mu'][k - 1] * ZS[k] for k in scenarios) >= 1 - a['epsilon'], name='17h_probability_coverage')
    model.addConstr(NW[0] == a['Nw0'], name='WBC_initial_input')
    for s in range(tau):
        model.addConstr(NW[s + 1] == NW[s] + h * (a['upsilon_w'] - a['nu_w'] * NW[s]), name=f'WBC_pre_delay[{s}]')
    for s in post_delay:
        model.addConstr(NW[s + 1] == NW[s] + h * (a['upsilon_w'] - a['nu_w'] * NW[s] - gp.quicksum(a['eta_w'][d] * B[d, s] for d in D)), name=f'13a_WBC_post_delay[{s}]')
        center = c['beta_w'] + gp.quicksum(j * a['Delta'] * ZW[s, j] for j in positive_grid_levels)
        model.addConstr(NW[s] - center <= a['Delta'] / 2, name=f'13b_grid_upper[{s}]')
        model.addConstr(-NW[s] + center <= a['Delta'] / 2, name=f'13c_grid_lower[{s}]')
        model.addConstr(gp.quicksum(ZW[s, j] for j in grid_levels) == 1, name=f'13d_grid_one_hot[{s}]')
        for d in D:
            # Deliberately no level-zero term in the authors' approximation.
            model.addConstr(B[d, s] == gp.quicksum((c['beta_w'] + j * a['Delta']) * V[d, s, j] for j in positive_grid_levels), name=f'13e_B_definition[{d},{s}]')
            for j in positive_grid_levels:
                model.addConstr(V[d, s, j] <= a['beta_conc'][d] * ZW[s, j], name=f'13f_V_selector[{d},{s},{j}]')
                model.addConstr(V[d, s, j] <= C[d, s - tau], name=f'13g_V_concentration[{d},{s},{j}]')
                model.addConstr(V[d, s, j] >= C[d, s - tau] + a['beta_conc'][d] * (ZW[s, j] - 1), name=f'13h_V_lower[{d},{s},{j}]')
    for s in states:
        model.addConstr(NN[s] == a['theta_neu'] * NW[s], name=f'neutrophil_fraction[{s}]')
        model.addConstr(NL[s] == a['theta_lym'] * NW[s], name=f'lymphocyte_fraction[{s}]')
    for d, pills in (('1', Z1), ('3', Z3)):
        for s in states:
            if s in pills and s in meals:
                model.addConstr(U[d, s] == a['alpha_pill'][d] * pills[s], name=f'A{d}_pill_mass[{s}]')
            else:
                model.addConstr(U[d, s] == 0, name=f'A{d}_outside_meals[{s}]')
        for m in days:
            model.addConstr(gp.quicksum(U[d, s] for s in a['day_indices'][m - 1]) <= a['beta_cum'][d], name=f'A{d}_daily_cap[{m}]')
    for m in days:
        model.addConstr(gp.quicksum(U['2', s] for s in a['day_indices'][m - 1]) <= a['beta_cum']['2'] * (1 - Z2[m]), name=f'A2_rest_daily_cap[{m}]')
        endpoint = min(a['alpha_rest']['2'], M - m)
        model.addConstr(gp.quicksum(1 - Z2[m + ell] for ell in range(endpoint + 1)) <= 1, name=f'A2_inclusive_rest_window[{m}]')
    model.update()
    return {'U': U, 'C': C, 'E': E, 'Z_E': ZE, 'Z_surg': ZS,
            'NW': NW, 'N_neu': NN, 'N_lym': NL, 'B': B, 'V': V, 'Z_w': ZW,
            'Z_1_pill': Z1, 'Z_2_rest': Z2, 'Z_3_pill': Z3}


def status_name(code):
    names = ('LOADED OPTIMAL INFEASIBLE INF_OR_UNBD UNBOUNDED CUTOFF ITERATION_LIMIT '
             'NODE_LIMIT TIME_LIMIT SOLUTION_LIMIT INTERRUPTED NUMERIC SUBOPTIMAL '
             'INPROGRESS USER_OBJ_LIMIT WORK_LIMIT MEM_LIMIT LOCALLY_OPTIMAL LOCALLY_INFEASIBLE').split()
    for name in names:
        if hasattr(GRB, name) and getattr(GRB, name) == code:
            return name
    return 'STATUS_' + str(code)


def numeric_attribute(model, attr):
    try:
        value = model.getAttr(attr)
        if isinstance(value, (int, float)) and math.isfinite(value):
            return value
    except (gp.GurobiError, AttributeError):
        pass
    return None


def statistics(model):
    result = {}
    for attr in ('NumVars', 'NumConstrs', 'NumNZs', 'NumBinVars', 'NumIntVars',
                 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                 'MinBound', 'MaxBound', 'MinRHS', 'MaxRHS'):
        value = numeric_attribute(model, attr)
        if value is not None:
            result[attr] = value
    return result


def variable_values(groups):
    # Nested dictionaries preserve label/index boundaries without delimiter ambiguity.
    result = {}
    for family, variables in groups.items():
        root = {}
        for index, variable in variables.items():
            indices = index if isinstance(index, tuple) else (index,)
            node = root
            for component in indices[:-1]:
                node = node.setdefault(str(component), {})
            value = float(variable.X)
            require(math.isfinite(value), 'Nonfinite incumbent value for ' + variable.VarName)
            node[str(indices[-1])] = value
        result[family] = root
    return result


def apply_checked_witness_start(data, groups, metadata):
    """Supply a verified primal start only; never change bounds or fix variables."""
    witness = data.get('metadata', {}).get('generation_validation', {}).get('witness')
    if witness is None:
        metadata['supplied_start'] = {'applied': False, 'reason': 'No full witness supplied'}
        return
    from constraint_validation import check_nested
    audit = check_nested(data, witness)
    require(audit['passed'], 'Supplied full start fails independent original-row validation')
    count = 0
    for family, variables in groups.items():
        for index, var in variables.items():
            key = index if isinstance(index, tuple) else (index,)
            value = witness[family]
            for component in key:
                value = value[str(component)]
            require(type(value) in (int, float) and math.isfinite(value), 'Nonfinite start coordinate')
            var.Start = float(value)
            count += 1
    require(count == audit['variables_checked'], 'Full start coordinate coverage mismatch')
    metadata['supplied_start'] = {'applied': True, 'variables': count,
        'original_objective': audit['objective_original'],
        'max_absolute_violation': audit['max_absolute_violation'],
        'bounds_or_rows_changed': False, 'variables_fixed': False,
        'native_incumbent_claimed': False}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    metadata = {'raw_status': None, 'requested_solver_time_seconds': args.time_limit if math.isfinite(args.time_limit) else None,
                'consumed_solver_time_seconds': 0.0, 'status_rechecks': [], 'numerical_warnings': [],
                'formulation': 'Complete stochastic MILP (17), literal discrete WBC approximation (13), all three Appendix A blocks',
                'formulation_notes': [
                    'WBC (13) is the authors approximation, not an exact physical-product reformulation.',
                    'Surgery (17g)-(17i) is the selected conservative surrogate; no original chance row is added.',
                    'All WBC levels are binary under page-7 prose; printed (13j) has only positive-level scope.',
                    'Positive-level-only (13e) is retained, so selection of level zero gives B=0.',
                    'Generator sampling ranges and analytical Euler stability premises are not added as model rows.']}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {},
              'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': metadata, 'error': None}
    model = None
    consumed = 0.0

    def call_gurobi(function):
        nonlocal consumed
        start = time.perf_counter()
        try:
            return function()
        finally:
            consumed += time.perf_counter() - start
            metadata['consumed_solver_time_seconds'] = consumed
            result['runtime_seconds'] = consumed

    def callback(m, where):
        if where == GRB.Callback.MESSAGE:
            text = m.cbGet(GRB.Callback.MSG_STRING).strip()
            lower = text.lower()
            if any(word in lower for word in ('warning', 'numerical', 'ill-conditioned', 'large matrix', 'large rhs', 'large bounds', 'quad precision', 'switch to quad')):
                if text not in metadata['numerical_warnings']:
                    metadata['numerical_warnings'].append(text)

    try:
        with open(args.instance, 'r', encoding='utf-8') as handle:
            data = json.load(handle)
        result['instance_id'] = field(data, 'metadata.instance_id')
        require(isinstance(result['instance_id'], str), 'metadata.instance_id must be a string')
        number(args.time_limit, '--time-limit', 0, True)
        coefficients = validate(data)
        A, L = data['S'] + 1, max(0, data['S'] - data['tau'])
        Qn, K, J, M, S = len(data['Q']), data['K'], len(data['meal_indices']), data['M'], data['S']
        Dn = len(data['D'])
        nv = (4 * Dn + 4) * A + Qn * A * K + K + (Dn + 1) * L * (K + 1) + J + M
        nr = (4 * Dn + 4) * A + S + 2 + Qn * K * (A + 1) + (3 + Dn + 3 * Dn * K) * L + 4 * M
        metadata['size_plan'] = {'variables': nv, 'linear_rows': nr,
                                 'profile_variable_allowance_exceeded': nv > 1000,
                                 'profile_row_allowance_exceeded': nr > 1500,
                                 'input_bytes': Path(args.instance).stat().st_size,
                                 'profile_serialized_allowance_exceeded': Path(args.instance).stat().st_size > 2 * 1024 * 1024}
        if Qn >= 8 and not args.validate_only:
            from stochastic_state_blocks import solve_blocks
            from constraint_validation import check_nested
            data['metadata'].pop('generation_validation',None)
            values,objective,record = solve_blocks(data,coefficients,build_core,variable_values,statistics,args.time_limit)
            metadata.update(record)
            consumed=record['total_optimization_seconds']
            stats=metadata['coefficient_statistics']
            require((stats['NumVars'],stats['NumConstrs'])==(nv,nr),'Full native dimensions disagree')
            report=check_nested(data,values)
            report['objective_difference']=abs(report['objective_original']-objective)
            report['passed'] &= report['objective_difference'] <= 1e-6
            require(report['passed'],'Independent original state or objective replay failed: '+str(report['violations'][:1]))
            metadata['original_model_validation']=report
            metadata['gurobi_version']=list(gp.gurobi.version())
            result.update(status='OPTIMAL' if record['original_formulation_optimality_certified'] else 'FEASIBLE',
                          objective_value=objective,variables=values,runtime_seconds=consumed,
                          mip_gap=abs(objective-record['ObjBound'])/max(1e-12,abs(objective)))
            return 0
        model = gp.Model('stochastic_neoadjuvant_17_discrete_WBC_13')
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.TimeLimit = args.time_limit
        try:
            model.Params.InfUnbdInfo = 1
            metadata['InfUnbdInfo'] = 1
        except gp.GurobiError as exc:
            metadata['InfUnbdInfo_note'] = str(exc)
        metadata['gurobi_version'] = list(gp.gurobi.version())
        metadata['parameters'] = {'Threads': 2, 'NodefileStart': 0.5, 'TimeLimit': args.time_limit,
                                  'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited'}
        groups = build(data, coefficients, model)
        apply_checked_witness_start(data, groups, metadata)
        metadata['coefficient_statistics'] = statistics(model)
        require(model.NumVars == nv, f'Internal variable-count mismatch: {model.NumVars} != {nv}')
        require(model.NumConstrs == nr, f'Internal row-count mismatch: {model.NumConstrs} != {nr}')
        metadata['raw_status'] = int(model.Status)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
        else:
            call_gurobi(lambda: model.optimize(callback))
            code = int(model.Status)
            if code == GRB.INF_OR_UNBD:
                metadata['initial_status'] = {'raw_status': code, 'status': status_name(code)}
                remaining = args.time_limit - consumed
                if remaining > 0:
                    model.Params.DualReductions = 0
                    model.Params.TimeLimit = remaining
                    model.reset()
                    record = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                              'raw_status': None, 'status': None, 'incumbent_found': False}
                    metadata['status_rechecks'].append(record)
                    call_gurobi(lambda: model.optimize(callback))
                    code = int(model.Status)
                    record.update(raw_status=code, status=status_name(code), incumbent_found=model.SolCount > 0)
                else:
                    metadata['status_recheck_skipped'] = 'No remaining Gurobi computation budget'
            metadata['raw_status'] = code
            result['status'] = status_name(code)
            metadata['sol_count'] = int(model.SolCount)
            if model.SolCount > 0:
                result['objective_value'] = numeric_attribute(model, 'ObjVal')
                result['mip_gap'] = numeric_attribute(model, 'MIPGap')
                result['variables'] = variable_values(groups)
                from constraint_validation import check_nested
                metadata['original_model_validation'] = check_nested(data, result['variables'])
                metadata['original_model_validation']['objective_difference'] = abs(
                    metadata['original_model_validation']['objective_original'] - result['objective_value'])
                metadata['original_model_validation']['passed'] &= metadata['original_model_validation']['objective_difference'] <= 1e-6
                if not metadata['original_model_validation']['passed']:
                    metadata['numerical_warnings'].append('Independent original-row replay failed; incumbent must not be accepted')
                    metadata['native_status_name'] = result['status']
                    result['status'] = 'ORIGINAL_MODEL_VALIDATION_FAILED'
                    result['error'] = 'Native incumbent failed independent original-row/objective validation'
                for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                    value = numeric_attribute(model, attr)
                    if value is not None:
                        metadata[key] = value
                for attr in ('MaxVio', 'ConstrResidual', 'BoundSVio', 'ConstrSVio'):
                    value = numeric_attribute(model, attr)
                    if value is not None:
                        metadata.setdefault('additional_quality', {})[attr] = value
            for attr in ('ObjBound', 'NodeCount', 'IterCount', 'Work', 'MemUsed', 'MaxMemUsed'):
                value = numeric_attribute(model, attr)
                if value is not None:
                    metadata[attr] = value
            if code == GRB.INFEASIBLE:
                remaining = args.time_limit - consumed
                if remaining > 0:
                    model.Params.TimeLimit = remaining
                    metadata['iis_time_limit_seconds'] = remaining
                    try:
                        call_gurobi(model.computeIIS)
                        metadata['iis_constraint_names'] = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
                        metadata['iis_variable_bounds'] = [
                            {'variable': var.VarName, 'lower': bool(var.IISLB), 'upper': bool(var.IISUB)}
                            for var in model.getVars() if var.IISLB or var.IISUB]
                        metadata['iis_minimal'] = bool(model.IISMinimal)
                    except Exception as exc:
                        metadata['iis_error'] = str(exc)
                else:
                    metadata['iis_skipped'] = 'No remaining Gurobi computation budget'
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = str(exc)
        metadata['exception_type'] = type(exc).__name__
        if model is not None:
            try:
                metadata['raw_status'] = int(model.Status)
            except (gp.GurobiError, AttributeError):
                pass
    finally:
        metadata['consumed_solver_time_seconds'] = consumed
        if result['runtime_seconds'] is None and consumed > 0:
            result['runtime_seconds'] = consumed
        output = Path(args.output)
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open('w', encoding='utf-8') as handle:
            json.dump(result,handle,separators=(',',':'),ensure_ascii=False,allow_nan=False)
            handle.write('\n')
        if model is not None:
            model.dispose()
    return 1 if result['status'] in ('ERROR', 'ORIGINAL_MODEL_VALIDATION_FAILED') else 0


if __name__ == '__main__':
    raise SystemExit(main())
