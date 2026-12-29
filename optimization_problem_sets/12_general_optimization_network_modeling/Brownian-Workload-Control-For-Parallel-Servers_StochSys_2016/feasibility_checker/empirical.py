"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as R


def near(x,y):
    return math.isclose(float(x),float(y),rel_tol=1e-12,abs_tol=1e-12)


# Supplemental pure-Python verification inserted in the checker.
def _renewal_check(x,z):
    import itertools
    from fractions import Fraction as Q
    assert set(z)=={'family','period_seconds','ps_share','enclosure'}
    assert z['family']=='odd_even_slots' and z['period_seconds']==1
    share=Q(z['ps_share']);assert Q(1,10)<=share<=Q(9,10)
    assert x['finite_index_r']==1 and 'two-point' in x['primitive_laws']
    d=float(Q(x['discount_per_minute']))
    def law(cat,j,ratio=1):
        r=Q(x[cat+'_rates'][j])*ratio;v=Q(x[cat+'_scv'][j])
        assert r>0 and v>0
        return tuple(map(float,(1/(2*r),(Q(1,2)+2*v)/r,1/(1+4*v))))
    def phi(y):
        a,b,p=y
        return math.exp(-d*a)*(1-p+p*math.exp(-d*b))
    def binomial(n,p):
        z=[(1-p)**n]
        for j in range(1,n+1):z.append(z[-1]*(n+1-j)/j*(p/(1-p)))
        assert abs(math.fsum(z)-1)<1e-11
        return z
    def completed(U,S,step,first):
        # Spitzer cycle identity for D_n=max_{j<=n}(A_j+S_j+...+S_n).
        # Discount credits are phi_first phi_service times exp(sum
        # E exp[-d max(U_1+...+U_k,S_1+...+S_k)]/k). A routed stream
        # interarrival groups step consecutive original interarrivals.
        a,z,p=U;b,w,q=S
        f=phi(U);g=phi(S);K=150
        rows=[]
        for k in range(1,K+1):
            mass=binomial(k*step,p)
            left=list(itertools.accumulate(mass))
            right=list(itertools.accumulate(m*math.exp(-d*(a*k*step+i*z))for i,m in reversed(list(enumerate(mass)))))[::-1]+[0.]
            value=0.
            for i,m in enumerate(binomial(k,q)):
                s=b*k+i*w
                j=max(0,min(len(mass),1+math.floor((s-a*k*step)/z)))
                value+=m*(right[j]+(left[j-1]*math.exp(-d*s)if j else 0))
            rows.append(value/k)
        u=min(f**step,g);tail=u**(K+1)/((K+1)*(1-u))
        assert tail<1e-12
        a=f**first*g*math.exp(math.fsum(rows))
        return a,a*math.exp(tail)
    lower=upper=0.
    for i,h in enumerate(x['holding_costs']):
        f=phi(law('arrival',i));lower+=float(Q(h))*f/(1-f)/d
    upper=lower
    # PS odd to dedicated, even to first server, which gives NE all
    # remaining slots. Carry unfinished work into the next slot.
    for i,j,m,r,t in [(0,0,2,2,share),(1,1,1,1,1-share),(0,2,2,1,1)]:
        assert x['activities_class_server'][j][0]==i
        a,b=completed(law('arrival',i),law('service',j,t),m,r)
        h=float(Q(x['holding_costs'][i]));f=math.exp(d/60)if t!=1 else 1.
        lower-=h*b*f/d;upper-=h*a/f/d
    lo,hi=z['enclosure']
    assert 0<lo<=hi and abs(lo-lower)<1e-8 and abs(hi-upper)<1e-8
    return [lower,upper]


def evaluate(x, s):
    if "physical_v13" in s:_renewal_check(x,s["physical_v13"])
    lam = list(map(R,x["arrival_rates"]))
    h = list(map(R,x["holding_costs"]))
    a = R(x["discount_per_minute"])

    # Static load allocation and one-dimensional Brownian reflection.
    mu = list(map(R,x["service_rates"]))
    idx = [(server,cls) for cls,server in x["activities_class_server"]]
    assert idx == [(0,0),(0,1),(1,0)] and len(h)==2 and min(h)>0
    scv = list(map(R,x["service_scv"]))
    asc=list(map(R,x["arrival_scv"]))
    assert len(asc)==2 and min(asc)>0
    assert type(s["holding_class_zero_based"]) is int and s["holding_class_zero_based"] in (0,1)
    effort=list(map(R,s['static_efforts']));assert len(effort)==3 and min(effort)>0
    assert effort[0]+effort[1]==1 and effort[2]==1
    assert lam[0]==mu[0]*effort[0]+mu[2]*effort[2] and lam[1]==mu[1]*effort[1]
    M=list(map(R,s['M']));z=list(map(R,s['server_duals']))
    assert len(z)==len(M)==2 and sum(z)==1 and all(M[i]*rate==z[k] for (k,i),rate in zip(idx,mu)) and sum(u*v for u,v in zip(lam,M))==1
    Sigma=[l*c for l,c in zip(lam,asc)]
    for j,(k,i) in enumerate(idx):Sigma[i]+=mu[j]*scv[j]*effort[j]
    sigma=sum(variance*y**2 for variance,y in zip(Sigma,M));k=min(v/y for v,y in zip(h,M))
    assert Sigma==list(map(R,s['covariance_diagonal'])) and R(s['workload_variance'])==sigma and k==R(s['workload_cost_rate'])==h[s['holding_class_zero_based']]/M[s['holding_class_zero_based']]
    assert R(s['optimal_value_squared_exact'])==k*k*sigma/(2*a**3) and near(s['brownian_optimum']**2,R(s['optimal_value_squared_exact']))

    assert s["brownian_optimum"] >= 0
    return math.sqrt(k * k * sigma / (2 * a**3))


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": ("Brownian reflection optimum plus independent finite renewal policy bounds. The finite cost is not claimed optimal." if "physical_v13" in decisions else "Static effort allocation, workload dual and Brownian reflection cost only. The finite-system rule is not replayed."),
            "objective_scope": "brownian_reflection", "optimality_scope": "brownian_reflection",
            "optimality_checked": True, "verified_optimum": score, "value": score}
