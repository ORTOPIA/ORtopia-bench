"""Finite disjunctive optimization with open period endpoints.

No fixed epsilon is subtracted from an endpoint.  For each discrete polyhedron
we maximize a common slack to test its relative open part.  A nonempty open
polyhedron has the same infimum as its closure.  A second slack maximization
on its optimal face distinguishes a minimum from an unattained infimum.
"""
import math
import time
import gurobipy as gp
from gurobipy import GRB
from solver_support import checked_optimize, number


def optimize_open_model(model, slack, data):
    model.update()
    deadline = data.get("_constraint_check_deadline",time.monotonic()+3600)
    model.Params.FeasibilityTol = 1e-9
    model.Params.IntFeasTol = 1e-9
    model.Params.OptimalityTol = 1e-9
    model.Params.MIPGap = 0
    model.Params.MIPGapAbs = 0
    objective = model.getObjective()
    coefficients = {v.VarName: v.Obj for v in model.getVars() if v.Obj}
    constant = objective.getConstant()
    binaries = [v for v in model.getVars() if v.VType == GRB.BINARY]
    best_infimum = math.inf
    witness = None
    patterns = 0
    rejected = 0
    history = []

    def run(m):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        checked_optimize(m, {**data, "time_limit_seconds": remaining})
        return m.Status in (GRB.OPTIMAL, GRB.INFEASIBLE)

    def values(m):
        return {v.VarName: v.X for v in m.getVars()}

    def evaluate(x):
        return constant + sum(c*x[n] for n, c in coefficients.items())

    def result(status, point=None, minimum=None, bound=None):
        return {"status": status, "primal": point, "objective_value": minimum,
                "infimum": best_infimum if math.isfinite(best_infimum) else None,
                "lower_bound": bound, "patterns_checked": patterns,
                "empty_open_patterns_rejected": rejected, "phase_history": history,
                "open_endpoint_method": "maximize common slack; never impose a fixed positive epsilon",
                "numerical_tolerance": 1e-9}

    while True:
        if not run(model):
            return result("TimeLimit", witness, evaluate(witness) if witness else None)
        if model.Status == GRB.INFEASIBLE:
            if math.isfinite(best_infimum):
                return result("InfimumNotAttained", witness, None, best_infimum)
            return result("Infeasible")
        lower = model.ObjVal
        if lower > best_infimum + 1e-7:
            return result("InfimumNotAttained", witness, None, best_infimum)
        pattern = [int(round(v.X)) for v in binaries]
        branch = model.copy()
        # Each branch must be a polyhedron: all disjunctions, including max(),
        # have explicit binaries in the caller.
        for v, bit in zip(binaries, pattern):
            w = branch.getVarByName(v.VarName)
            w.LB = w.UB = bit
        eps = branch.getVarByName(slack.VarName)
        branch.setObjective(eps, GRB.MAXIMIZE)
        if not run(branch):
            return result("TimeLimit", witness, evaluate(witness) if witness else None, lower)
        patterns += 1
        interior = branch.ObjVal if branch.SolCount else 0
        history.append({"closure_objective": lower, "maximum_interior_slack": interior})
        if 0 < interior <= 1e-8:
            return result("NumericallyUnresolved", bound=lower)
        if interior > 1e-8:
            interior_point = values(branch)
            if witness is None or evaluate(interior_point) < evaluate(witness):
                witness = interior_point
            best_infimum = min(best_infimum, lower)
            branch_objective = constant + gp.quicksum(c*branch.getVarByName(n) for n, c in coefficients.items())
            branch.addConstr(branch_objective == lower, name="optimal_face")
            if not run(branch):
                return result("TimeLimit", witness, evaluate(witness), lower)
            face_slack = branch.ObjVal if branch.SolCount else 0
            history[-1]["maximum_optimal_face_slack"] = face_slack
            if face_slack > 1e-8:
                point = values(branch)
                return result("Optimal", point, evaluate(point), lower)
            if 0 < face_slack <= 1e-8:
                return result("NumericallyUnresolved", witness, None, lower)
        else:
            rejected += 1
        # Exclude only this complete discrete pattern, never a period globally.
        model.addConstr(gp.quicksum(1-v if bit else v for v, bit in zip(binaries, pattern)) >= 1)
