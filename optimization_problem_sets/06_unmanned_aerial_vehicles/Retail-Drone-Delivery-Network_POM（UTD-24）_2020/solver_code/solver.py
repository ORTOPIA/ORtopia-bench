
import math
from solver_support import cli, number

def check_solution(data, result, tolerance=1e-7):
    """Check every constraint of the continuous P^M, including n=0."""
    try:
        n, omega, beta = (float(result["solution"][key]) for key in ("n", "omega", "beta"))
        if not all(math.isfinite(v) for v in (n, omega, beta)):
            raise ValueError("All decision values must be finite")
        violations = {"coverage": max(0.0, n*beta-math.pi),
                      "n_nonnegative": max(0.0, -n),
                      "omega_nonnegative": max(0.0, -omega),
                      "beta_nonnegative": max(0.0, -beta)}
        if not all(math.isfinite(v) for v in violations.values()):
            raise ValueError("Nonfinite constraint residual")
        return {"passed": max(violations.values()) <= tolerance,
                "scope": "all_P_M_constraints", "tolerance": tolerance,
                "constraint_violations": violations, "maximum_violation": max(violations.values()),
                "continuous_n": True, "zero_activity_boundary_checked": n == 0}
    except (KeyError, TypeError, ValueError, OverflowError) as exc:
        return {"passed": False, "scope": "all_P_M_constraints", "error": str(exc)}


def solve(data):
    forbidden=[k for k in data if k=="varepsilon" or k.endswith("_lower_bound") or k.endswith("_upper_bound")]
    if forbidden:raise ValueError("Appendix parameters are not part of P^M: "+str(forbidden))
    M=number(data["M"],"M",1,integer=True)
    lam=number(data["lambda"],"lambda",0,strict=True)
    m,alpha,k=[number(data[name],name,0) for name in ("m","alpha","k")]
    if m==0:
        result = {"status":"Optimal","objective_value":0,"solution":{"n":0,"omega":0,"beta":0},
                  "verification":{"proof":"All objective terms are nonpositive and n=0 attains zero"}}
        result["validation"] = check_solution(data, result)
        result["verification"].update(result["validation"])
        return result
    if alpha==0 or k==0:
        return {"status":"Unbounded","objective_value":None,"reason":"Positive revenue with zero speed cost or zero network cost"}
    h=sum(i**-0.5 for i in range(1,M+1));hm=sum(i**0.5 for i in range(1,M+1))
    A=2*lam*m*h/math.sqrt(M)
    B=2*lam*alpha*(2*hm-h)/M**1.5
    z=A/(5*B)
    H=(4*A/5)*(math.pi*z)**0.25
    n=(3*H/(8*k))**0.8
    beta=math.pi/n
    omega=math.sqrt(z/beta)
    revenue=2*n*lam*m*h*math.sqrt(beta*omega/M)
    delivery=2*n*lam*alpha*math.sqrt(omega**5*beta**3/M**3)*(2*hm-h)
    profit=revenue-delivery-k*n*n
    reduced=H*n**0.75-k*n*n
    result = {"status":"Optimal","objective_value":profit,"solution":{"n":n,"omega":omega,"beta":beta},
        "promised_times":{str(i):i*beta/(M*omega) for i in range(1,M+1)},
        "method":"exact analytic optimization of the selected continuous P^M",
        "verification":{"passed":abs(profit-reduced)<=1e-7*max(1,abs(profit)),
            "objective_recomputed":reduced,"coverage_violation":max(0,n*beta-math.pi),
            "proof":"Set z=beta*omega^2. Optimize z^(1/4)(A-Bz), giving z=A/(5B); coverage is tight, leaving H*n^(3/4)-k*n^2 with a unique positive global maximum."}}
    result["validation"] = check_solution(data, result)
    result["verification"]["passed"] = result["verification"]["passed"] and result["validation"]["passed"]
    return result

if __name__=="__main__":cli(solve)
