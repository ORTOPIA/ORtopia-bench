"""
带随机需求的共享单车再平衡问题 (BRPSD) Gurobi求解器
基于论文: The Bike sharing Rebalancing Problem with Stochastic Demands

目标: min 行驶成本 + ε*c_min*期望惩罚
"""
import json
import os
import sys
import math
from collections import defaultdict
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

GRB_STATUS = {
    1: "LOADED", 2: "OPTIMAL", 3: "INFEASIBLE", 4: "INF_OR_UNBD",
    5: "UNBOUNDED", 6: "CUTOFF", 7: "ITERATION_LIMIT", 8: "NODE_LIMIT",
    9: "TIME_LIMIT", 10: "SOLUTION_LIMIT", 11: "INTERRUPTED", 12: "NUMERIC",
    13: "SUBOPTIMAL", 14: "INPROGRESS", 15: "USER_OBJ_LIMIT",
}


def check_subtour_constraints(x_values, stations, tolerance=1e-5):
    """Certify ALL lazy SEC subsets through the integral successor graph.

    If the rounded graph has no station-only cycle, every nonempty station
    subset has at most |S|-1 internal selected arcs. The global positive
    rounding error bounds the residual of every one of those subsets.
    """
    station_set = set(stations)
    successor, predecessor = {}, {}
    errors = []
    rounding_excess = 0.0
    for (i, j), raw in x_values.items():
        value = float(raw)
        if not math.isfinite(value) or value < -tolerance or value > 1+tolerance or abs(value-round(value)) > tolerance:
            errors.append("Invalid binary arc value")
            continue
        selected = round(value)
        if i in station_set and j in station_set:
            rounding_excess += max(0.0, value-selected)
        if selected:
            if i in station_set:
                if i in successor:
                    errors.append("Multiple selected successors")
                successor[i] = j
            if j in station_set:
                if j in predecessor:
                    errors.append("Multiple selected predecessors")
                predecessor[j] = i
    if set(successor) != station_set or set(predecessor) != station_set:
        errors.append("Every station must have one incoming and outgoing selected arc")
    cycles = []
    for start in stations:
        path, positions = [], {}
        node = start
        while node in station_set and node not in positions:
            positions[node] = len(path)
            path.append(node)
            node = successor.get(node)
        if node in positions:
            cycles.append(path[positions[node]:])
    if cycles:
        errors.append("Station-only cycle violates SEC or the two-cycle constraint")
    if rounding_excess > tolerance:
        errors.append("Numerical rounding excess too large to certify every SEC subset")
    return {"passed": not errors, "checked_family": "all nonempty S subset V0 with |S|>2",
            "all_subsets_certified": not errors, "station_only_cycles": cycles[:20],
            "global_positive_rounding_error": rounding_excess, "tolerance": tolerance,
            "proof": "An acyclic station-only successor graph has at most |S|-1 internal rounded arcs for every nonempty S. The sum of positive raw-minus-rounded errors over all station arcs upper-bounds each subset's excess.",
            "errors": errors}


def solve(data, time_limit=3600, verbose=False):
    if "bicycle_population" in data:
        from bicycle_flow import solve_bicycle
        return solve_bicycle(data,time_limit)[0]
    """求解共享单车再平衡问题"""
    
    # 解析数据
    sets = data['sets']
    params = data['parameters']
    stations_data = data['stations']
    scenarios_data = data['scenarios']
    costs_raw = data['c']
    
    V0 = sets['V0']
    Omega = sets['Omega']
    
    Q = params['Q']
    epsilon = params['varepsilon']
    delta = params['delta']
    c_min = params['c_min']
    
    # 所有节点: 0=仓库, V0=站点
    V = [0] + V0
    
    # 解析站点数据
    H = {}
    d_init = {}
    for sid, sinfo in stations_data.items():
        i = int(sid)
        H[i] = sinfo['H']
        d_init[i] = sinfo['d']
    
    # 解析场景数据
    p = {}
    q = {}
    for omega_str, omega_info in scenarios_data.items():
        omega = int(omega_str)
        p[omega] = omega_info['p']
        q_data = omega_info['q']
        for j_str, q_val in q_data.items():
            q[(int(j_str), omega)] = q_val
    
    # 解析成本
    c = {}
    for key, val in costs_raw.items():
        if isinstance(key, str) and key.startswith('('):
            parts = key.strip('()').split(',')
            i, j = int(parts[0]), int(parts[1])
            c[(i, j)] = val
    
    # 弧集合
    A = [(i, j) for i in V for j in V if i != j and (i, j) in c]
    
    # 创建模型
    model = gp.Model("BRPSD")
    model.setParam('OutputFlag', 1 if verbose else 0)
    model.setParam('TimeLimit', 3600)
    model.setParam('Threads', 2)
    model.setParam('IntFeasTol', 1e-9)
    
    # 决策变量
    x = model.addVars(A, vtype=GRB.BINARY, name="x")
    f = model.addVars([(i, j, omega) for (i, j) in A for omega in Omega], lb=0, vtype=GRB.CONTINUOUS, name="f")
    s_minus = model.addVars([(j, omega) for j in V0 for omega in Omega], lb=0, vtype=GRB.CONTINUOUS, name="s_minus")
    s_plus = model.addVars([(j, omega) for j in V0 for omega in Omega], lb=0, vtype=GRB.CONTINUOUS, name="s_plus")
    
    # 目标函数
    travel_cost = gp.quicksum(c[i, j] * x[i, j] for (i, j) in A)
    penalty = epsilon * c_min * gp.quicksum(
        p[omega] * (s_minus[j, omega] + s_plus[j, omega])
        for j in V0 for omega in Omega
    )
    model.setObjective(travel_cost + penalty, GRB.MINIMIZE)
    
    # 约束: 每个站点入度=1
    for j in V0:
        model.addConstr(
            gp.quicksum(x[i, j] for i in V if (i, j) in A) == 1,
            name=f"in_degree_{j}"
        )
    
    # 约束: 每个站点出度=1
    for j in V0:
        model.addConstr(
            gp.quicksum(x[j, i] for i in V if (j, i) in A) == 1,
            name=f"out_degree_{j}"
        )
    
    # 约束: 对称性
    for i in V0:
        for j in V0:
            if i != j and (i, j) in A and (j, i) in A:
                model.addConstr(x[i, j] + x[j, i] <= 1, name=f"sym_{i}_{j}")
    
    # 子回路消除: 通过 Lazy Constraints 回调动态添加
    A_set = set(A)

    def _find_subtours(x_vals, V0_list):
        # Each station has one selected successor. Extract actual station cycles,
        # including the cycle containing ALL stations (model line 47).
        stations = set(V0_list)
        successor = {i: j for (i, j), value in x_vals.items() if value > 0.5 and i in stations}
        finished = set()
        cycles = []
        for start in V0_list:
            if start in finished:
                continue
            positions, path = {}, []
            node = start
            while node in stations and node not in finished and node not in positions:
                positions[node] = len(path)
                path.append(node)
                node = successor.get(node)
            if node in positions:
                cycle = path[positions[node]:]
                if len(cycle) > 2:
                    cycles.append(cycle)
            finished.update(path)
        return cycles

    def subtour_callback(model_cb, where):
        if where == GRB.Callback.MIPSOL:
            x_vals = {}
            for (i, j) in A:
                val = model_cb.cbGetSolution(x[i, j])
                if val > 0.5:
                    x_vals[(i, j)] = val
            subtours = _find_subtours(x_vals, V0)
            for tour in subtours:
                S = set(tour)
                model_cb.cbLazy(
                    gp.quicksum(x[i, j] for i in S for j in S
                                if i != j and (i, j) in A_set) <= len(S) - 1
                )

    model.setParam('LazyConstraints', 1)
    
    # 约束: 流量上限
    for (i, j) in A:
        for omega in Omega:
            model.addConstr(f[i, j, omega] <= Q * x[i, j], name=f"flow_cap_{i}_{j}_{omega}")
    
    # 约束: 流平衡 (模型: Σ f_{ji} - Σ f_{ij} = q_j + s- - s+, 即 outflow - inflow)
    for j in V0:
        for omega in Omega:
            in_flow = gp.quicksum(f[i, j, omega] for i in V if (i, j) in A)
            out_flow = gp.quicksum(f[j, i, omega] for i in V if (j, i) in A)
            q_val = q[(j, omega)]
            model.addConstr(
                out_flow - in_flow == q_val + s_minus[j, omega] - s_plus[j, omega],
                name=f"flow_balance_{j}_{omega}"
            )
    
    # 约束: 违规上限
    for j in V0:
        for omega in Omega:
            d_j = d_init[j]
            H_j = H[j]
            model.addConstr(s_minus[j, omega] <= min(math.ceil(delta * H_j), d_j), name=f"s_minus_ub_{j}_{omega}")
            model.addConstr(s_plus[j, omega] <= min(math.ceil(delta * H_j), H_j - d_j), name=f"s_plus_ub_{j}_{omega}")
    
    # 求解（使用回调进行动态子回路消除）
    checked_optimize(model, subtour_callback)
    
    status_str = GRB_STATUS.get(model.Status, str(model.Status))
    
    if model.Status not in [GRB.OPTIMAL, GRB.SUBOPTIMAL, GRB.TIME_LIMIT] or model.SolCount == 0:
        return {
            "status": status_str,
            "objective": None,
            "error": "No solution found"
        }
    
    # 提取结果
    routes = [(i, j) for (i, j) in A if x[i, j].X > 0.5]
    subtour_validation = check_subtour_constraints({a: x[a].X for a in A}, V0)
    if not subtour_validation['passed']:
        raise ValueError('Lazy subtour-family validation failed: '+str(subtour_validation['errors']))
    
    return {
        "status": "OPTIMAL" if model.Status == GRB.OPTIMAL else status_str,
        "objective": model.ObjVal,
        "objective_bound": model.ObjBound,
        "gap": model.MIPGap,
        "validation": {**model._full_constraint_validation,
                       "lazy_SEC": subtour_validation,
                       "passed": model._full_constraint_validation['passed'] and subtour_validation['passed']},
        "decision_values": {v.VarName: v.X for v in model.getVars()},
        "subtour_check_passed": not _find_subtours({a: x[a].X for a in A}, V0),
        "routes": routes,
        "travel_cost": round(sum(c[i, j] * x[i, j].X for (i, j) in A), 2),
        "expected_penalty": round(epsilon * c_min * sum(
            p[omega] * (s_minus[j, omega].X + s_plus[j, omega].X)
            for j in V0 for omega in Omega
        ), 2)
    }


if __name__ == "__main__":
    if len(sys.argv) > 1:
        data_path = sys.argv[1]
    else:
        script_dir = os.path.dirname(os.path.abspath(__file__))
        data_path = os.path.join(script_dir, "instances", "train", "small_2.json")
    
    with open(data_path, 'r', encoding='utf-8') as f:
        data = json.load(f)
    
    result = solve(data)
    print(json.dumps(result, ensure_ascii=False, default=str))
