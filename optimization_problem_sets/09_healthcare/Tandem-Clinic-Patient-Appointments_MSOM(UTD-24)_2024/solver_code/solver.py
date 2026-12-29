
from solver_support import CHECKS, cli, number, unique
from model_impl import solve_instance

def solve(data):
    if data.get("clinic_roster_layout")=="tandem-appointments-f64-v1":
        from shared_clinic import solve_roster
        return solve_roster(data)
    if data.get('matrix_layout')=='indexed_tandem':
        from clinic_model import solve_clinic
        return solve_clinic(data)
    sets, p = data["sets"], data["parameters"]
    patients = unique(sets["K"], "K")
    stations = unique(sets["N"], "N")
    scenarios = unique(sets["Omega"], "Omega")
    for k in patients:
        w = number(p["C_W_k"][k], "C_W_k", 0)
        l = number(p["C_L_k"][k], "C_L_k", 0)
        if l > w:
            raise ValueError("C_L_k must not exceed C_W_k")
    for n in stations:
        c = number(p["C_I_n"][n], "C_I_n", 0)
        r = number(p["C_R_n"][n], "C_R_n", 0)
        if r > c:
            raise ValueError("C_R_n must not exceed C_I_n")
        number(p["C_O_n"][n], "C_O_n", 0)
        number(p["T_n"][n], "T_n", 0, integer=True)
        for omega in scenarios:
            for k in patients:
                number(p["delta"][omega][k][n], "delta", 0, integer=True)
    result = solve_instance(data)
    if result.get("objective_value") is not None:
        costs = []
        max_error = 0
        for omega in scenarios:
            z = result["scenario_results"][omega]
            s, r, v, f = (z[key] for key in ("start_times","ready_times","available_times","finish_times"))
            delta = p["delta"][omega]
            a = result["appointment_schedule"]
            cost = 0
            for ki, k in enumerate(patients):
                gw = sum(s[k][n]-r[k][n] for n in stations)
                for n in stations:
                    max_error = max(max_error, abs(s[k][n]-max(r[k][n], v[k][n])))
                gl = sum(r[k][n]-s[k][stations[ni-1]]-delta[k][stations[ni-1]]
                         for ni,n in enumerate(stations) if ni)
                cost += p["C_W_k"][k]*gw+p["C_L_k"][k]*gl
                for ni,n in enumerate(stations):
                    expected_r = a[k][n] if ni == 0 else max(a[k][n], s[k][stations[ni-1]]+delta[k][stations[ni-1]])
                    expected_v = a[k][n] if ki == 0 else max(a[k][n], s[patients[ki-1]][n]+delta[patients[ki-1]][n])
                    max_error = max(max_error, abs(r[k][n]-expected_r), abs(v[k][n]-expected_v))
            for n in stations:
                expected_f = max(p["T_n"][n], s[patients[-1]][n]+delta[patients[-1]][n])
                max_error = max(max_error, abs(f[n]-expected_f))
                gi = sum(s[k][n]-v[k][n] for k in patients)
                gr = sum(v[k][n]-s[patients[ki-1]][n]-delta[patients[ki-1]][n]
                         for ki,k in enumerate(patients) if ki)
                cost += p["C_I_n"][n]*gi+p["C_R_n"][n]*gr+p["C_O_n"][n]*(f[n]-p["T_n"][n])
            costs.append(cost)
        obj = sum(costs)/len(costs)
        result["verification"] = {"independent_objective": obj,
            "objective_error": abs(obj-result["objective_value"]), "max_relation_error": max_error,
            "passed": max(max_error,abs(obj-result["objective_value"])) <= 1e-4}
    if CHECKS and CHECKS[-1].get("has_incumbent"):
        result["validation"] = CHECKS[-1]["full_constraint_validation"]
        result["decision_values"] = CHECKS[-1]["primal_values"]
    return result

if __name__ == "__main__":
    cli(solve)
