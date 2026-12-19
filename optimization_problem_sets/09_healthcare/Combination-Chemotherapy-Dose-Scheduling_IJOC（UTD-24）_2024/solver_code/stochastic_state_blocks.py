"""Block construction and terminal-state pricing for a shared finite-horizon MILP."""
import math
import time

import gurobipy as gp
from gurobipy import GRB
import numpy as np
from scipy import sparse


def arrays(data):
    q = data['Q']
    drugs = data['D']
    h = data['h']
    steps, scenarios = data['S'], data['K']
    decay = 1 - h * data['Lambda']
    first = np.array([[math.log(data['N0_scenario'][i][str(k + 1)]) for k in range(scenarios)] for i in q])
    limit = np.array([[math.log(data['Ninf_scenario'][i][str(k + 1)]) for k in range(scenarios)] for i in q])
    maxima = first.max(axis=0)
    total = maxima + np.log(np.exp(first - maxima).sum(axis=0))
    share = first - total
    rates = np.array([[data['rho'][d][i] for d in drugs] for i in q])
    effect = np.array([[data['eta_cancer'][d][i] for d in drugs] for i in q])
    g = effect[:, :, None] * np.exp(-rates[:, :, None] * np.arange(steps) * h)
    terminal_zero = decay**steps * first + (1 - decay**steps) * limit
    weights = (h * g * (decay**np.arange(steps - 1, -1, -1))).reshape(len(q), -1)
    return first, limit, share, g, terminal_zero, weights


def projected_point(data, coefficients, build_core, deadline, av):
    first, limit, share, g, zero, weights = av
    q, steps, kcount = len(first), data['S'], data['K']
    kset = range(kcount)
    pinf = np.array([coefficients['Pinf'][i] for i in data['Q']])
    with gp.Model('terminal_projection') as model:
        model.Params.OutputFlag = 0
        model.Params.Threads = 1
        model.Params.MIPGap = 0
        model.Params.MIPGapAbs = 1e-8
        model.Params.FeasibilityTol = 1e-9
        model.Params.IntFeasTol = 1e-9
        groups = build_core(data, coefficients, model)
        eff = [groups['E'][d, t] for d in data['D'] for t in range(steps)]
        # Keep the full objective constant outside the MILP to avoid a false relative-gap exit.
        model.setObjective(gp.LinExpr((-weights.sum(axis=0)).tolist(), eff), GRB.MINIMIZE)
        constant = math.fsum(zero[:, 0])
        rows = set()
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError('Terminal projection exhausted its budget')
            model.Params.TimeLimit = remaining
            model.optimize()
            if not model.SolCount:
                raise ValueError('No incumbent in the terminal relaxation')
            x = np.array([v.X for v in eff])
            choices = np.array([groups['Z_surg'][k + 1].X for k in kset])
            terminal = zero - (weights @ x)[:, None]
            error = terminal - coefficients['P_surg'] - share - pinf[:, None] * (1 - choices)
            if error.max() <= 2e-9:
                point = {name: {i: v.X for i, v in block.items()} for name, block in groups.items()}
                return point, dict(objective=constant + model.ObjVal, lower_bound=constant + model.ObjBound,
                    raw_status=int(model.Status), separated_rows=len(rows), possible_terminal_rows=q * kcount)
            old_count = len(rows)
            for k in kset:
                ids = np.where(error[:, k] > 2e-9)[0]
                if len(ids) > 64:
                    ids = ids[np.argpartition(-error[ids, k], 63)[:64]]
                for i in ids:
                    key = (int(i), k)
                    if key not in rows:
                        rows.add(key)
                        model.addConstr(zero[i, k] - gp.LinExpr(weights[i].tolist(), eff) <=
                            coefficients['P_surg'] + share[i, k] + pinf[i] * (1 - groups['Z_surg'][k + 1]))
            if len(rows) == old_count:
                raise ValueError('Native relaxation did not satisfy installed terminal rows')


def solve_blocks(data, coefficients, build_core, variable_values, statistics, duration):
    started = time.monotonic()
    deadline = started + duration
    av = arrays(data)
    first, limit, share, g, _, _ = av
    point, certificate = projected_point(data, coefficients, build_core, deadline, av)
    q, kcount = first.shape
    steps, h = data['S'], data['h']
    index = np.arange(q * kcount, dtype=np.int32).reshape(q, kcount)
    qids = np.arange(q)
    dlist = data['D']
    with gp.Model('complete_shared_schedule') as model:
        model.Params.Threads = 1
        model.Params.OutputFlag = 0
        model.Params.FeasibilityTol = 1e-9
        model.Params.IntFeasTol = 1e-9
        core = build_core(data, coefficients, model)
        offset = model.NumVars
        # State array order is (time, category, scenario). Every recurrence and terminal row is retained.
        states = model.addMVar((steps + 1, q, kcount), lb=-GRB.INFINITY)
        model.update()
        ncols = model.NumVars
        rows = np.arange(index.size, dtype=np.int32)
        block = index.size
        def add_rows(columns, values, rhs, sense):
            r = np.repeat(rows, len(columns))
            c = np.column_stack([np.broadcast_to(v, index.shape).ravel() for v in columns]).ravel()
            v = np.column_stack([np.broadcast_to(v, index.shape).ravel() for v in values]).ravel()
            matrix = sparse.csr_matrix((v, (r, c)), shape=(block, ncols))
            model.addMConstr(matrix, None, sense, np.asarray(rhs).reshape(-1))
        add_rows([offset + index], [1.], first, '=')
        trajectories = np.empty((steps + 1, q, kcount))
        trajectories[0] = first
        for t in range(steps):
            dc = [core['E'][d, t].index for d in dlist]
            add_rows([offset + (t + 1) * block + index, offset + t * block + index] + dc,
                     [1., h * data['Lambda'] - 1.] + [h * g[:, j, t, None] for j in range(len(dlist))],
                     h * data['Lambda'] * limit, '=')
            effect = g[:, :, t] @ np.array([point['E'][d, t] for d in dlist])
            trajectories[t + 1] = trajectories[t] + h * (data['Lambda'] * (limit - trajectories[t]) - effect[:, None])
        pinf = np.array([coefficients['Pinf'][i] for i in data['Q']])[:, None]
        z = np.array([core['Z_surg'][k + 1].index for k in range(kcount)])
        add_rows([offset + steps * block + index, z], [1., pinf], coefficients['P_surg'] + share + pinf, '<')
        states[steps, :, 0].Obj = 1.
        for name, family in core.items():
            for ix, var in family.items():
                var.Start = point[name][ix]
        states.Start = trajectories
        del trajectories
        model.update()
        model.Params.MIPGap = 0
        model.Params.TimeLimit = max(.001, deadline - time.monotonic())
        target = certificate['lower_bound']
        def finish(m, where):
            if where == GRB.Callback.MIPSOL and abs(m.cbGet(GRB.Callback.MIPSOL_OBJ) - target) <= 5e-7:
                m.terminate()
        model.optimize(finish)
        if model.SolCount < 1:
            raise ValueError('Complete native model returned no incumbent')
        objective = model.ObjVal
        solution = variable_values(core)
        native = states.X
        solution['P'] = {label: {str(t): {str(k + 1): float(native[t, i, k]) for k in range(kcount)}
                      for t in range(steps + 1)} for i, label in enumerate(data['Q'])}
        exact = abs(objective - target) <= 5e-7
        bound = target if exact else max(target, model.ObjBound)
        return solution, objective, dict(raw_status=int(model.Status), sol_count=int(model.SolCount),
            coefficient_statistics=statistics(model), ObjBound=bound, full_model_runtime=model.Runtime,
            terminal_projection=certificate, total_optimization_seconds=time.monotonic() - started,
            original_formulation_optimality_certified=exact)
