"""
高铁快递两阶段随机规划 Gurobi求解器 - 严格按照 02_mathematical_model.tex 实现
基于论文: Express delivery with high-speed railway

完整模型 [M0] (eq 1-14):
  第一阶段变量: α_k (integer), μ_k (binary), β_k (binary)
  第二阶段变量: γ^w_{k,i} (integer), θ^w_i (integer), λ^w_{k,s} (integer)

  (1) max Σ_w p_w * y(w) - Σ_{k∈K2} F1_k α_k - Σ_{k∈K3} F2_k β_k
  (6) y(w) = Σ_k Σ_i (cP3_i - cP1_{k,i}) γ^w_{k,i} - Σ_i cP2_i θ^w_i
  (2) μ_k ≤ α_k ≤ N μ_k
  (7) Σ_k γ^w_{k,i} + θ^w_i = n^w_i          (demand satisfaction)
  (8) Σ_i γ^w_{k,i} ≤ c_1                     (K1 capacity)
  (9) Σ_i γ^w_{k,i} ≤ u^w_k(1-μ_k) + c_2 α_k (K2 capacity)
  (10) Σ_i g1_{i,s_k} γ^w_{k,i} = λ^w_{k,s_k} (initial load)
  (11) λ^w_{k,s} = Σ_{s'} u_{k,s's} λ^w_{k,s'} + Σ_i (g1_{i,s}-g2_{i,s}) γ^w_{k,i} (load propagation)
  (12) λ^w_{k,s} ≤ c_3 β_k                    (K3 capacity)
  (13) Σ_i (g1_{i,s}+g2_{i,s}) γ^w_{k,i} ≤ Q_{k,s} (station capacity)
"""
import sys
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
import json
import os
import time as time_module

GRB_STATUS = {
    1: "LOADED", 2: "OPTIMAL", 3: "INFEASIBLE", 4: "INF_OR_UNBD",
    5: "UNBOUNDED", 6: "CUTOFF", 7: "ITERATION_LIMIT", 8: "NODE_LIMIT",
    9: "TIME_LIMIT", 10: "SOLUTION_LIMIT", 11: "INTERRUPTED", 12: "NUMERIC",
    13: "SUBOPTIMAL", 14: "INPROGRESS", 15: "USER_OBJ_LIMIT",
}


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

def solve(data):
    if 'rail_scenarios' in data:
        from rail_scenarios import solve_rail
        return solve_rail(data)
    """求解高铁快递两阶段随机规划 - 完整DEP (eq 1-14)"""
    start = time_module.time()

    try:
        # ===================== 提取集合 =====================
        K1 = data["K1"]
        K2 = data["K2"]
        K3 = data["K3"]
        K = data["K"]
        I = data["I"]
        W = data["W"]
        S_all = data["S"]
        S_k = data["S_k"]

        # ===================== 提取参数 =====================
        capacity = data["capacity"]
        costs = data["costs"]
        probs = data["scenario_probability"]["p_w"]
        demand = data["demand"]["n_w_i"]
        u_w_k_data = data["loading_unloading_limit"]["u_w_k"]
        order_attrs = data["order_attributes"]
        other = data["other_parameters"]

        c1_k = capacity["c_1"]
        c2_k = capacity["c_2"]
        c3_k = capacity["c_3"]
        F1_k = costs["F1_k"]
        F2_k = costs["F2_k"]
        cP3_i = costs["cP3_i"]
        cP2_i = costs["cP2_i"]

        N_param = other["N"]

        # cP3 和 cP2 按 service_type 索引
        def get_cP3(i):
            st = order_attrs[i]["service_type"]
            return float(cP3_i[st])

        def get_cP2(i):
            st = order_attrs[i]["service_type"]
            return float(cP2_i[st])

        # Fixed (6) needs actual per-train/order transportation costs, never rescaled weight.
        missing=[]
        if 'cP1_ki' not in costs: missing.append('costs.cP1_ki[k][i]')
        if 'Q_k_s' not in data: missing.append('Q_k_s[k][s] for all global S')
        if 'u_k_sprime_s' not in data: missing.append('u_k_sprime_s[k][sprime][s]')
        if missing: raise ValueError('Missing fixed-model parameters: '+', '.join(missing))
        transport_cost=costs['cP1_ki'];Q_data=data['Q_k_s'];transition=data['u_k_sprime_s']
        def scalar_capacity(raw,keys,name):
            if not keys:return None
            if isinstance(raw,dict):
                vals=[float(raw[k]) for k in keys]
                if len(set(vals))!=1:raise ValueError(name+' is scalar in fixed02; heterogeneous per-train capacities require a different model')
                return vals[0]
            return float(raw)
        c1=scalar_capacity(c1_k,K1,'c_1');c2=scalar_capacity(c2_k,K2,'c_2');c3=scalar_capacity(c3_k,K3,'c_3')
        def get_cP1(k,i):return float(transport_cost[k][i])

        # n^w_i: 场景w下订单i的需求量
        def get_n_w_i(w, i):
            return float(demand[w][i])

        # u^w_k: 场景w下列车k的基础装卸上限
        def get_u_w_k(w, k):
            return float(u_w_k_data[w][k])

        # p_w: supplied probabilities; no silent normalization
        total_p = sum(float(probs[w]) for w in W)
        if abs(total_p-1)>1e-6 or any(float(probs[w])<0 for w in W):raise ValueError('Scenario probabilities must be nonnegative and sum to one')
        def get_p_w(w):return float(probs[w])

        # ===================== 创建模型 =====================
        model = gp.Model("Railway_Freight_DEP")
        model.setParam('OutputFlag', 1)
        model.setParam('Threads',2)
        model.setParam('TimeLimit',3600)

        # ===== 第一阶段决策变量 (eq 3,4,5) =====
        alpha = {}
        mu = {}
        for k in K2:
            alpha[k] = model.addVar(lb=0, vtype=GRB.INTEGER, name=f"alpha_{k}")
            mu[k] = model.addVar(vtype=GRB.BINARY, name=f"mu_{k}")
        beta = {}
        for k in K3:
            beta[k] = model.addVar(vtype=GRB.BINARY, name=f"beta_{k}")

        # ===== 第二阶段决策变量 (eq 14) =====
        gamma = {}  # γ^w_{k,i}: 场景w下列车k运输订单i的量
        theta = {}  # θ^w_i: 场景w下订单i的溢出量
        lam = {}    # λ^w_{k,s}: 场景w下列车k在站s的在途量
        for w in W:
            for k in K:
                for i in I:
                    gamma[w, k, i] = model.addVar(lb=0, vtype=GRB.INTEGER, name=f"gamma_{w}_{k}_{i}")
            for i in I:
                theta[w, i] = model.addVar(lb=0, vtype=GRB.INTEGER, name=f"theta_{w}_{i}")
            for k in K:
                for s in S_k[k]:
                    lam[w, k, s] = model.addVar(lb=0, vtype=GRB.INTEGER, name=f"lambda_{w}_{k}_{s}")

        model.update()

        # ===== 目标函数 (eq 1 + eq 6) =====
        # y(w) = Σ_k Σ_i (cP3_i - cP1_{k,i}) γ^w_{k,i} - Σ_i cP2_i θ^w_i
        second_stage_revenue = gp.quicksum(
            get_p_w(w) * (
                gp.quicksum((get_cP3(i) - get_cP1(k, i)) * gamma[w, k, i] for k in K for i in I) -
                gp.quicksum(get_cP2(i) * theta[w, i] for i in I)
            )
            for w in W
        )
        first_stage_cost = (
            gp.quicksum(float(F1_k[k]) * alpha[k] for k in K2) +
            gp.quicksum(float(F2_k[k]) * beta[k] for k in K3)
        )
        model.setObjective(second_stage_revenue - first_stage_cost, GRB.MAXIMIZE)

        # ===== 约束 (2): μ_k ≤ α_k ≤ N·μ_k =====
        for k in K2:
            model.addConstr(mu[k] <= alpha[k], name=f"eq2_mu_lb_{k}")
            model.addConstr(alpha[k] <= N_param * mu[k], name=f"eq2_alpha_ub_{k}")

        # ===== 约束 (7): 需求满足: Σ_k γ^w_{k,i} + θ^w_i = n^w_i =====
        for w in W:
            for i in I:
                model.addConstr(
                    gp.quicksum(gamma[w, k, i] for k in K) + theta[w, i] == get_n_w_i(w, i),
                    name=f"eq7_demand_{w}_{i}")

        # ===== 约束 (8): K1列车容量: Σ_i γ^w_{k,i} ≤ c_1_k =====
        for w in W:
            for k in K1:
                cap = c1
                model.addConstr(
                    gp.quicksum(gamma[w, k, i] for i in I) <= cap,
                    name=f"eq8_cap_K1_{w}_{k}")

        # ===== 约束 (9): K2列车容量: Σ_i γ^w_{k,i} ≤ u^w_k(1-μ_k) + c_2·α_k =====
        for w in W:
            for k in K2:
                u_wk = get_u_w_k(w, k)
                model.addConstr(
                    gp.quicksum(gamma[w, k, i] for i in I) <= u_wk * (1 - mu[k]) + c2 * alpha[k],
                    name=f"eq9_cap_K2_{w}_{k}")

        # ===== 约束 (10): 初始装载: Σ_i g1_{i,s_k} γ^w_{k,i} = λ^w_{k,s_k} =====
        # g1_{i,s} = 1 如果订单i的起点是站s, 否则为0
        for w in W:
            for k in K:
                stations = S_k[k]
                s_k_first = stations[0]  # s_k: 列车k的首站
                if (w, k, s_k_first) in lam:
                    model.addConstr(
                        gp.quicksum(
                            (1 if order_attrs[i]["origin"] == s_k_first else 0) * gamma[w, k, i]
                            for i in I
                        ) == lam[w, k, s_k_first],
                        name=f"eq10_init_load_{w}_{k}_{s_k_first}")

        # ===== 约束 (11): 在途量传播: λ^w_{k,s} = Σ_{s'} u_{k,s's} λ^w_{k,s'} + Σ_i (g1_{i,s}-g2_{i,s}) γ^w_{k,i} =====
        # 简化: 对于按序经过各站的列车, λ_{k,s} = λ_{k,s_prev} + Σ_i (g1_{i,s}-g2_{i,s}) γ^w_{k,i}
        for w in W:
            for k in K:
                stations = S_k[k]
                for idx in range(1, len(stations)):
                    s = stations[idx]
                    s_prev = stations[idx - 1]
                    if (w, k, s) in lam and (w, k, s_prev) in lam:
                        model.addConstr(
                            lam[w, k, s] == gp.quicksum(float(transition[k][sp][s])*lam[w,k,sp] for sp in stations) + gp.quicksum(
                                ((1 if order_attrs[i]["origin"] == s else 0) -
                                 (1 if order_attrs[i]["destination"] == s else 0)) * gamma[w, k, i]
                                for i in I
                            ),
                            name=f"eq11_load_prop_{w}_{k}_{s}")

        # ===== 约束 (12): K3列车容量: λ^w_{k,s} ≤ c_3_k·β_k =====
        for w in W:
            for k in K3:
                for s in S_k[k]:
                    if (w, k, s) in lam:
                        model.addConstr(
                            lam[w, k, s] <= c3 * beta[k],
                            name=f"eq12_cap_K3_{w}_{k}_{s}")

        # ===== 约束 (13): 站台装卸能力: Σ_i (g1_{i,s}+g2_{i,s}) γ^w_{k,i} ≤ Q_{k,s} =====
        # Fixed Q[k,s] is separate from scenario base capacity u[w,k].
        for w in W:
            for k in K:
                for s in S_all:
                    Q_val = float(Q_data[k][s])
                    model.addConstr(
                        gp.quicksum(
                            ((1 if order_attrs[i]["origin"] == s else 0) +
                             (1 if order_attrs[i]["destination"] == s else 0)) * gamma[w, k, i]
                            for i in I
                        ) <= Q_val,
                        name=f"eq13_station_{w}_{k}_{s}")

        # ===================== 求解 =====================
        # Feasible all-rejected starting policy is part of the original model via theta.
        for v in model.getVars(): v.Start=0.0
        for w in W:
            for i in I: theta[w,i].Start=get_n_w_i(w,i)
        checked_optimize(model)

        status_str = GRB_STATUS.get(model.Status, str(model.Status))

        if model.Status not in [GRB.OPTIMAL, GRB.SUBOPTIMAL, GRB.TIME_LIMIT] or model.SolCount == 0:
            return {"status": status_str.lower(), "objective": None, "error": "No solution found",
                    "runtime_seconds": time_module.time() - start}

        # ===================== 提取结果 =====================
        alpha_sol = {k: int(round(alpha[k].X)) for k in K2}
        mu_sol = {k: int(round(mu[k].X)) for k in K2}
        beta_sol = {k: int(round(beta[k].X)) for k in K3}

        selected_PT = [k for k in K2 if mu_sol[k] == 1]
        selected_FT = [k for k in K3 if beta_sol[k] == 1]

        gamma_sol = {}
        for w in W:
            gamma_sol[w] = {}
            for k in K:
                for i in I:
                    val = int(round(gamma[w, k, i].X))
                    if val > 0:
                        gamma_sol[w][f"{k},{i}"] = val

        theta_sol = {}
        for w in W:
            for i in I:
                val = int(round(theta[w, i].X))
                if val > 0:
                    theta_sol[f"{w},{i}"] = val

        legacy = _audit_model(model)
        if not legacy["passed"]: raise ValueError("Selected-model audit failed")
        return {
            "status": "optimal" if model.Status == GRB.OPTIMAL else status_str.lower(),
            "validation": model._full_constraint_validation,
            "legacy_validation": legacy,
            "variables": {v.VarName:v.X for v in model.getVars()},
            "best_bound": model.ObjBound,
            "mip_gap": model.MIPGap,
            "objective": model.ObjVal,
            "selected_piggyback_trains": selected_PT,
            "selected_freight_trains": selected_FT,
            "coaches_allocated": {k: alpha_sol[k] for k in K2 if alpha_sol[k] > 0},
            "second_stage_assignments_sample": {w: gamma_sol[w] for w in W[:2] if gamma_sol.get(w)},
            "unmet_demand_sample": {k: v for k, v in list(theta_sol.items())[:10]},
            "runtime_seconds": time_module.time() - start
        }

    except Exception as exc:
        import traceback
        return {"status": "input_or_model_error" if isinstance(exc,(KeyError,ValueError)) else "runtime_error", "objective":None, "error": str(exc),
                "traceback": traceback.format_exc(),
                "runtime_seconds": time_module.time() - start}


if __name__ == "__main__":
    if len(sys.argv) > 1:
        inst_path = sys.argv[1]
    else:
        script_dir = os.path.dirname(os.path.abspath(__file__))
        inst_path = os.path.join(script_dir, "instances", "train", "small_2.json")

    with open(inst_path, 'r', encoding='utf-8') as f:
        data = json.load(f)

    result = solve(data)
    print(json.dumps(result, indent=2, ensure_ascii=False, default=str))
