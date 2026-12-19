from solver_support import checked_optimize
import json
import time as time_module
import math
import gurobipy as gp
from gurobipy import GRB

GRB_STATUS = {
    1: 'LOADED', 2: 'OPTIMAL', 3: 'INFEASIBLE', 4: 'INF_OR_UNBD',
    5: 'UNBOUNDED', 6: 'CUTOFF', 7: 'ITERATION_LIMIT', 8: 'NODE_LIMIT',
    9: 'TIME_LIMIT', 10: 'SOLUTION_LIMIT', 11: 'INTERRUPTED', 12: 'NUMERIC',
    13: 'SUBOPTIMAL', 14: 'INPROGRESS', 15: 'USER_OBJ_LIMIT',
}


def solve(data):
    """
    JOCR-R (Min-Cost): Joint Optimization of Customer Location Clustering
    and Drone-based Routing.
    Math model constraints (2)-(12) from the paper.
    """
    start = time_module.time()
    try:
        params = data.get("parameters", {})
        locations = data.get("locations", [])
        n = len(locations)  # includes depot at index 0
        L = list(range(n))
        depot = 0

        CD1 = params.get("C_D1", 100)       # fixed cost per drone
        CD2 = params.get("C_D2", 1.0)       # drone travel cost/mile
        CT = params.get("C_T", 2.0)         # truck travel cost/mile
        G_max = params.get("G", 3)         # max drones
        K_max = params.get("K", n)         # max clusters (focal points)
        F_range = params.get("F_l", [])      # max flight range per location
        M = params.get("M", 10000)

        coords = [(loc["A_l"], loc["B_l"]) for loc in locations]

        def euclidean(i, j):
            return math.sqrt((coords[i][0] - coords[j][0])**2 + (coords[i][1] - coords[j][1])**2)

        def rectilinear(i, j):
            return abs(coords[i][0] - coords[j][0]) + abs(coords[i][1] - coords[j][1])

        D_E = {(i, j): euclidean(i, j) for i in L for j in L}
        D_R = {(i, j): rectilinear(i, j) for i in L for j in L}

        model = gp.Model("JOCR_R_MinCost")
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = 3600

        # Decision variables
        # x[l,l']: l assigned to focal point l'  (x[l',l']=1 means l' is a focal point)
        x = model.addVars(L, L, vtype=GRB.BINARY, name="x")
        # y[l,l']: truck travels from focal l to focal l'
        y = model.addVars(L, L, vtype=GRB.BINARY, name="y")
        # g: number of drones used
        g = model.addVar(lb=0, ub=G_max, vtype=GRB.INTEGER, name="g")
        # u[l]: subtour elimination order
        u = model.addVars(L[1:], lb=1, ub=K_max-1, vtype=GRB.INTEGER, name="u")
        for i in L:
            y[i,i].UB = 0

        # Objective (Min-Cost JOCR-R)
        drone_cost = 2 * CD2 * gp.quicksum(x[l, lp] * D_E[l, lp] for l in L for lp in L)
        truck_cost = CT * gp.quicksum(y[l, lp] * D_R[l, lp] for l in L for lp in L)
        model.setObjective(CD1 * g + drone_cost + truck_cost, GRB.MINIMIZE)

        # (2) At most K focal points
        model.addConstr(gp.quicksum(x[l, l] for l in L) <= K_max, "c2")

        # (3) Can only assign to a focal point
        for l in L:
            for lp in L:
                model.addConstr(x[l, lp] <= x[lp, lp], f"c3_{l}_{lp}")

        # (4) Each location assigned to exactly one focal point
        for l in L:
            model.addConstr(gp.quicksum(x[l, lp] for lp in L) == 1, f"c4_{l}")

        # (5) Depot is always a focal point
        model.addConstr(x[depot, depot] == 1, "c5")

        # (6) Cluster size <= g+1
        for lp in L:
            model.addConstr(gp.quicksum(x[l, lp] for l in L) <= g + 1, f"c6_{lp}")

        # (7) Drone count limit
        model.addConstr(g <= G_max, "c7")

        # (8) Flight range constraint
        if F_range:
            for l in L:
                for lp in L:
                    if l != lp:
                        fl = F_range[l] if l < len(F_range) else M
                        model.addConstr(x[l, lp] * D_E[l, lp] <= fl, f"c8_{l}_{lp}")

        # (9) Truck route out-degree = focal point indicator
        for l in L:
            model.addConstr(
                gp.quicksum(y[l, lp] for lp in L if lp != l) == x[l, l],
                f"c9_{l}"
            )

        # (10) Truck route in-degree = focal point indicator
        for l in L:
            model.addConstr(
                gp.quicksum(y[lp, l] for lp in L if lp != l) == x[l, l],
                f"c10_{l}"
            )

        # (11) Subtour elimination (MTZ)
        for l in L:
            for lp in L:
                if l != lp and l != depot and lp != depot:
                    model.addConstr(
                        u[l] - u[lp] + (K_max - 1) * y[l, lp] + (K_max - 3) * y[lp, l] <= K_max - 2,
                        f"c11_{l}_{lp}"
                    )

        checked_optimize(model, data)

        status_str = GRB_STATUS.get(model.Status, str(model.Status))
        obj_val = None
        if model.SolCount > 0:
            obj_val = float(model.ObjVal)
        return {
            'status': status_str.lower(),
            'objective_value': obj_val,
            'solve_time': round(time_module.time() - start, 4),
        }
    except Exception as e:
        return {'status': 'Error', 'error': str(e)}


