
from solver_support import cli, number, unique, CHECKS
from model_impl import solve as run_model

def solve(data):
    if data.get("shared_terminal_slots"):
        from terminal_charging import solve_terminal
        return solve_terminal(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    s=data["sets"];p=data["parameters"]
    for key in ("B","K","Q","YI"):unique(s[key],key)
    unique(s["Psi"],"Psi",False)
    if list(s["Q"])!=list(range(1,len(s["Q"])+1)):raise ValueError("Q must be 1..H")
    if list(p["N"])!=list(range(1,len(s["Q"])+1)):raise ValueError("N must be 1..H")
    v=number(p["v"],"v",0,strict=True)
    for b in s["B"]:
        number(p["lambda_b"][b],"lambda_b",0)
        if number(p["beta_b"][b],"beta_b",0)>100:raise ValueError("SOC must not exceed 100")
    for key in ("zeta","W","tau"):number(p[key],key,0)
    for key in ("S_k","a_k","mu_s","mu_d"):
        for k in s["K"]:number(p[key][k],key,0)
    for key in ("Cs","Cd","rho1","rho2"):number(p["penalty_coefficients"][key],key,0)
    M=number(p["M"],"M",0,strict=True)
    # Ensure deactivated time/SOC rows cannot become restrictive under known bounded states.
    need=max(100,v*len(s["Q"]),max(p["lambda_b"].values()),
        max(p["zeta"]*max((1+p["tau"])*p["mu_s"][k],p["mu_d"][k]) for k in s["K"]))
    if M<need:raise ValueError("M is too small for the stated time/SOC ranges")
    result=run_model(data);result["objective_value"]=result.get("objective")
    if result["objective_value"] is not None:
        sol=result["solution"];pen=p["penalty_coefficients"]
        served={k:sum(a["route"]==k and not a["deadhead"] for a in sol["assignments"]) for k in s["K"]}
        dead={k:sum(a["route"]==k and a["deadhead"] for a in sol["assignments"]) for k in s["K"]}
        obj=sum(pen["Cs"]*abs(p["S_k"][k]-served[k])+pen["Cd"]*abs(p["a_k"][k]-dead[k]) for k in s["K"])
        obj-=pen["rho1"]*sum(sol["phi"].values());obj+=pen["rho2"]*sol["G_b"]
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-result["objective_value"]),
            "passed":abs(obj-result["objective_value"])<1e-5,"fixed_arrival":p["lambda_b"],"fixed_initial_soc":p["beta_b"]}
    if result.get('validation') and not result['verification']['passed']:
        result['validation']['passed']=False;result['status']='validation_failed'
    return result

if __name__=="__main__":cli(solve)
