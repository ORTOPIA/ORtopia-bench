
import math
from solver_support import cli, number

def _coefficients(data):
    q,m,N,tau = [number(data[k],k,1,integer=True) for k in ("q","m","N","tau_m")]
    if m != N*tau: raise ValueError("m must equal N*tau_m")
    alpha = number(data["alpha"],"alpha",0,strict=True)
    eps = number(data["epsilon"],"epsilon",0,strict=True)
    if eps >= 1: raise ValueError("epsilon must be smaller than 1")
    ct,beta,gk,ga,gs,sk = [number(data[k],k,0) for k in ("c_T","beta","gamma_k","gamma_a","gamma_s","sigma_k")]
    def values(key,size,positive=False):
        a = data[key]
        if len(a)!=size: raise ValueError(f"{key} must contain {size} values")
        return [number(v,key,0,strict=positive) for v in a]
    speed=values("v_j",m,True)
    ma=values("mu_i_a",m*q,True); sa=values("sigma_i_a",m*q)
    ms=values("mu_i_s",m*q); ss=values("sigma_i_s",m*q)
    means=values("mu_k_top_N",N)
    groups=[]
    for j in range(1,N+1):
        group=[number(v,"j_i",1,integer=True) for v in data["j_i"][str(j)]]
        if len(group)!=tau or len(set(group))!=tau or sorted((v-1)//N for v in group)!=list(range(tau)):
            raise ValueError("Each driver must have one batch in every round")
        if any(v>m for v in group):raise ValueError("Batch index out of range")
        groups.append(group)
    if sorted(v for group in groups for v in group)!=list(range(1,m+1)):
        raise ValueError("Driver groups must partition all batches")
    for j in range(N+1,m+1):
        if number(data["a_j"][str(j)],"a_j",0,integer=True)!=(j-1)//N:
            raise ValueError("a_j must be floor((j-1)/N)")
    travel=[beta*math.sqrt(q+1)/v for v in speed]
    C=(sum(travel)+sum(sum(ms[r] for j in g for r in range((j-1)*q,j*q))+
        gs*math.sqrt(sum(ss[r]**2 for j in g for r in range((j-1)*q,j*q))) for g in groups))/(m*q)
    R=(sum(ms)+sum(travel))/(N*sum(ma))
    K=(sum(means)+gk*math.sqrt(N)*sk)/N
    # Every service restriction is A/P+B <= alpha; P>0 permits exact multiplication.
    rows=[]
    for j in range(1,m+1):
        ix=range((j-1)*q+1,j*q); sx=range((j-1)*q,j*q)
        A=sum(ma[r] for r in ix)+ga*math.sqrt(sum(sa[r]**2 for r in ix))
        B=sum(ms[r] for r in sx)+gs*math.sqrt(sum(ss[r]**2 for r in sx))+travel[j-1]
        rows.append((f"G_{j}",A,B))
    for j in range(N+1,m+1):
        for i in range(1,(j-1)//N+1):
            ix=range((j-i*N)*q,(j-1)*q+1)
            sx=[r for ell in range(i+1) for r in range((j-ell*N-1)*q,(j-ell*N)*q)]
            A=-sum(ma[r] for r in ix)+ga*math.sqrt(sum(sa[r]**2 for r in ix))
            B=sum(ms[r] for r in sx)+gs*math.sqrt(sum(ss[r]**2 for r in sx))+sum(travel[j-ell*N-1] for ell in range(i+1))
            rows.append((f"F_{j}_{i}",A,B))
    return C,R,K,alpha,eps,ct,rows

def check_solution(data, candidate, tolerance=1e-7):
    """Direct substitution in (14b)-(14f), including the strict domains."""
    try:
        C,R,K,alpha,eps,ct,rows=_coefficients(data)
        P=number(candidate['P'],'candidate.P',0,strict=True)
        w=number(candidate['w'],'candidate.w',0,strict=True)
        residuals={name:max(0.0,A/P+B-alpha) for name,A,B in rows}
        residuals.update({'14d':max(0.0,R*P-(1-eps)),
                         '14e':max(0.0,K-R*P*w),'14f_P_upper':max(0.0,P-1)})
        objective=C*P*w+(1-P)*ct
        error=abs(number(candidate['objective_value'],'objective')-objective)
        maximum=max(residuals.values(),default=0.0)
        return {'passed':maximum<=tolerance and error<=tolerance,
                'complete_for_tex_model':True,'checked_service_rows':len(rows),
                'residuals':residuals,'max_violation':maximum,'objective_error':error,
                'strict_P_and_w_positive':True,'tolerance':tolerance}
    except (KeyError,ValueError,TypeError,OverflowError,ZeroDivisionError) as exc:
        return {'passed':False,'complete_for_tex_model':False,'reason':str(exc)}

def solve(data):
    C,R,K,alpha,eps,ct,rows=_coefficients(data)
    lo,hi=0.0,1.0
    if R>0: hi=min(hi,(1-eps)/R)
    if R==0 and K>0:
        return {"status":"Infeasible","objective_value":None,"reason":"positive participation threshold with R=0"}
    for name,A,B in rows:
        rhs=alpha-B
        if rhs>0: lo=max(lo,A/rhs)
        elif rhs<0: hi=min(hi,A/rhs)
        elif A>0:
            return {"status":"Infeasible","objective_value":None,"reason":name}
    if hi<=0 or lo>hi+1e-12:
        return {"status":"Infeasible","objective_value":None,"feasible_P_interval":[lo,hi]}
    P=hi
    if K==0 and C>0:
        # The selected mathematical model requires strictly positive w.
        return {"status":"InfimumNotAttained","objective_value":None,
                "infimum_value":(1-P)*ct,"P":P,"w_limit":0,
                "reason":"K_N=0 and C>0: w approaches zero but w=0 is excluded"}
    w=K/(R*P) if K>0 else 1.0
    objective=C*P*w+(1-P)*ct
    violations={name:max(0,A/P+B-alpha) for name,A,B in rows}
    violations["utilization"]=max(0,R*P-(1-eps))
    violations["participation"]=max(0,K-R*P*w)
    maximum=max(violations.values(),default=0)
    result={"status":"Optimal","objective_value":objective,"P":P,"w":w,
            "coefficients":{"C":C,"R":R,"K_N":K},"feasible_P_interval":[max(0,lo),hi],
            "method":"exact elimination of w and intersection of affine inequalities in P",
            "verification":{"max_constraint_violation":maximum,"passed":maximum<=1e-7,
                "proof":"At fixed P, minimal CPw equals C*K_N/R; the remaining objective (1-P)*c_T is nonincreasing in P."}}

    result['validation']=check_solution(data,result)
    if not result['validation']['passed']:raise ValueError('Full model feasibility check failed')
    return result

if __name__ == "__main__":
    cli(solve)
