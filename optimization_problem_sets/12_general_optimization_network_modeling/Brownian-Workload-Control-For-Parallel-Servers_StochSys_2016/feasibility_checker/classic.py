"""Check archived small and medium policy submissions against their exact input identities."""
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sys

PID = "P0506"
ARCHIVED = ('0271403cc66f14bfbda809ba28071e66bbe72451b1944d0c0e363164352d97b9', '45eaa4dd31a65456f52f58f7b8a5f366e954fc4efd0276f263e2368bb4463b98')


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def unique(pairs):
    result = dict(pairs)
    need(len(pairs)==len(result), "Duplicate JSON fields")
    return result


def invalid(value):
    raise ValueError("Invalid number " + value)


def check(pid, instance, solution, scratch):
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if digest not in ARCHIVED or pid != PID:
        return dict(passed=None, state="unsupported_input", reason="Expected an archived small or medium instance")
    if not __debug__:
        return dict(passed=None, state="check_error", reason="Enable Python assertions")
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"solver_code"/"methods"))
    try:
        d = json.loads(instance.read_bytes())
        row = json.loads(solution.read_bytes(), object_pairs_hook=unique, parse_constant=invalid)
        need(type(row) is dict and row.get("instance_sha256",digest)==digest and row.get("problem_id",PID)==PID,
             "Incorrect submission identity")
        if "schema_version" in row:
            need(row.get("schema_version")=="benchmark.template.v1" and "template" not in row and
                 row["instance_sha256"]==digest and row["problem_id"]==PID, "Incorrect template")
            row = row["decisions"]
        need(type(row) is dict and row.get("instance_id",d.get("id",d.get("case")))==d.get("id",d.get("case")),
             "Incorrect instance ID")
        v = row["variables"]
        need(type(v) is dict and v, "Missing decisions")
        objective, scope = evaluate(d,v)
        if row.get("objective_value") is not None:
            if objective is None:
                return dict(passed=None, feasible=True, state="evaluation_unavailable",
                            reason="No scalar objective certificate for this input")
            need(type(row["objective_value"]) in (int,float) and
                 math.isclose(row["objective_value"],objective,rel_tol=1e-10,abs_tol=1e-10), "Objective mismatch")
        # evaluate() checks every parameter of the registered minimal oblique
        # regulator and its full control lift, even if its value is not scalar.
        return dict(passed=True, feasible=True, objective_value=objective,
                    verification_scope=scope, problem_id=pid, verified_policy_match=True,
                    optimality_checked=True, optimality_passed=True)
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,ArithmeticError,AssertionError) as exc:
        return dict(passed=False,problem_id=pid,error=f"{type(exc).__name__}: {exc}")


def check_explicit_reflection(v, p, g, full, pos, diag, P):
    """Verify explicit path equations against the workload map, including its lift."""
    a = p["derived"]
    n = len(g)
    def numeric(x, y):
        if isinstance(y, list):
            return isinstance(x, list) and len(x) == len(y) and all(
                numeric(i, j) for i, j in zip(x, y))
        return type(x) in (float, int) and F(str(x)) == F(str(y))

    law = a["workload_brownian_law"]
    need(numeric(v["reduced_G"], g) and numeric(v["initial_control"], [0]*n)
         and numeric(law["initial"], [0]*n), "Incorrect reflection matrix or initial condition")
    common = {"policy", "reduced_G", "filtration", "initial_control"}
    if n == 1 and "reduced_control" in v:
        need(set(v) == common | {"barrier", "reduced_control", "retained_idle_server",
             "full_control_per_unit_U", "buffer_per_unit_workload"}, "Unexpected scalar reflection fields")
        need(v["filtration"] == "completed natural filtration of the workload Brownian motion xi"
             and numeric(v["barrier"], [0]) and P == [[0]], "Incorrect reflection barrier or information")
        need(v["reduced_control"] == f"U(t) = max(0, -min_{{0<=s<=t}} xi(s)) / {diag[0]}",
             "Incorrect scalar running supremum")
        need(numeric(v["retained_idle_server"], pos[0]) and
             numeric(v["full_control_per_unit_U"], [int(i == pos[0]) for i in range(1,len(full[0])+1)]),
             "Incorrect full-control lift")
        buf = v["buffer_per_unit_workload"]
        def dot(row):
            return sum(F(str(x))*F(str(y)) for x, y in zip(row, buf, strict=True))
        need(isinstance(buf, list) and all(type(x) in (int,float) and x >= 0 for x in buf)
             and dot(a["M"][0]) == 1 and dot(p["cost"]["class_holding_rates"]) == F(str(a["kappa"][0])),
             "Allocation fails workload or holding cost identity")
        return
    fields = {"driver", "control_equations", "workload", "retained_full_columns_1_based",
              "full_control_from_reduced_1_based_zero_means_unused"}
    need(set(v)-{"optimality"} == common | fields, "Unexpected multidimensional reflection fields")
    need(v["filtration"] == "augmented natural filtration of xi"
         and v["workload"] == "W(t) = xi(t) + reduced_G U(t)"
         and isinstance(v["driver"], dict) and v["driver"].keys() == law.keys()
         and all(numeric(v["driver"][k], law[k]) for k in law), "Incorrect driving process or information")
    # For unit diagonal and triangular dependence the controls are uniquely
    # defined by induction, coinciding exactly with the least fixed point.
    equations = []
    for i, row in enumerate(P):
        need(diag[i] == 1 and not any(row[i:]), "Explicit rule requires triangular unit-diagonal reflection")
        body = f"-xi{i+1}(s)"
        for j, x in enumerate(row[:i]):
            if x:
                label = str(float(x))
                need(F(label) == x, "Reflection coefficient has no exact decimal rendering")
                body += f" + {label}*U{j+1}(s)"
        equations.append(f"U{i+1}(t) = max(0, sup_{{0<=s<=t}} ({body}))")
    need(v["control_equations"] == equations, "Regulator equations do not match the reflection matrix")
    inverse = [0]*len(full[0])
    for j, k in enumerate(pos, 1):
        inverse[k-1] = j
    need(numeric(v["retained_full_columns_1_based"], pos) and
         numeric(v["full_control_from_reduced_1_based_zero_means_unused"], inverse),
         "Incorrect reduced-to-full position map")


def evaluate(d,v):
    from independent import control_matrices, pair, pairs, LIFT, LEAST
    p = d["base_instance"]["parameters"]
    a = p["derived"]
    g, full = [[list(map(F,row)) for row in a[key]] for key in ("reduced_G","G")]
    kappa = list(map(F,a["kappa"]))
    diag, _, P, _, contraction, _, _ = control_matrices(g,full,kappa)
    n = p["network"]["server_count"]
    pos = list(range(n+1,len(full[0])+1))+[p["selection"]["retained_idle_server"]]
    need([[r[j-1] for j in pos] for r in full]==g, "Bad full-to-reduced map")
    expected = dict(kind="minimal_oblique_reflection",full_from_reduced_rule=LIFT,
                    one_based_full_positions=pos,
                    parameters=dict(P=pairs(P),contraction=pair(contraction),diagonal=[pair(x) for x in diag],rule=LEAST))
    if v.get("policy") == "minimal_reflection":
        check_explicit_reflection(v, p, g, full, pos, diag, P)
    else:
        need(json.dumps(v,sort_keys=True,allow_nan=False)==json.dumps(expected,sort_keys=True,allow_nan=False),
             "Reflection, contraction or lift is inconsistent")
    value = None
    if len(g)==1:
        law = a["workload_brownian_law"]
        gamma, mu, var = p["cost"]["discount_rate"], law["drift"][0], law["covariance_rate"][0][0]
        value = float(kappa[0])*(math.sqrt(mu*mu+2*gamma*var)+mu)/(2*gamma*gamma)
    return value, "Normalized reflection, weighted contraction and admissible full control lift"
