from math import comb, inf, nextafter, lcm

from fractions import Fraction

from functools import lru_cache

import hashlib

import numpy as np

from mpmath import iv

BASE=32

KEY_SCALE=BASE**4

INC=(1,BASE,BASE**2,BASE**3)  # no sale, sale, by price

def optimize(s,c,t,design):
    """Backward induction with integers. The actual evaluator's beta is absent."""
    horizon=s*t
    assert horizon<BASE and design["prior_weights"]==[1,1]
    prices=design["prices"]
    assert len(prices)==2 and all(isinstance(v,int) and v>0 for v in prices)
    probabilities=[]
    for intercept,slope in design["parameter_support_exp"]:
        aa,bb=Fraction(*intercept),Fraction(*slope)
        odds=[aa*bb**p for p in prices]
        probabilities.append([v/(1+v) for v in odds])
    den=lcm(*(v.denominator for row in probabilities for v in row))
    atoms=[tuple(int(den*p) for q in row for p in (1-q,q)) for row in probabilities]
    powers=[[tuple(a**k for k in range(horizon+1)) for a in kind] for kind in atoms]
    scale=[den**k for k in range(horizon+1)]
    policies=[{} for _ in range(horizon)]
    @lru_cache(None)
    def evidence(code):
        counts=[(code//m)%BASE for m in INC]
        pair=[kind[0][counts[0]]*kind[1][counts[1]]*kind[2][counts[2]]*kind[3][counts[3]] for kind in powers]
        return pair[0],pair[1],sum(counts)
    @lru_cache(None)
    def value(j,stock,code):
        if j==horizon:return 0
        boundary=(j+1)%s==0
        if stock==0:return value(j+1,c if boundary else 0,code)
        w0,w1,obs=evidence(code)
        candidate=[]
        for u,p in enumerate(prices):
            miss=value(j+1,c if boundary else stock,code+INC[2*u])
            success=value(j+1,c if boundary else stock-1,code+INC[2*u+1])
            income=p*(w0*atoms[0][2*u+1]+w1*atoms[1][2*u+1])*scale[horizon-obs-1]
            candidate.append(income+miss+success)
        pick=int(candidate[1]>candidate[0])
        policies[j][stock*KEY_SCALE+code]=pick
        return candidate[pick]
    root=Fraction(value(0,c,0),2*scale[horizon])
    arrays=[]
    for layer in policies:
        keys=np.array(sorted(layer),dtype=np.int64)
        act=np.array([layer[k] for k in keys],dtype=np.int8)
        arrays.append((keys,act))
    value.cache_clear()
    evidence.cache_clear()
    return policies,arrays,root,probabilities

def q(beta, price):
    return 1/(1+iv.exp(-(iv.mpf(beta[0])+iv.mpf(beta[1])*price)))

def outward(interval):
    return [nextafter(float(interval.a),-inf),nextafter(float(interval.b),inf)]

def clairvoyant_upper(s,c,t,beta,limits):
    """An upper envelope over continuous prices and all histories, at the test beta."""
    old=[0.]*(c+1)
    b=iv.mpf(beta[1])
    for _ in range(s):
        new=[0.]
        for stock in range(1,c+1):
            # Both successors are already upper bounds. The Bellman operator is
            # monotone in those two successors, so optimising this surrogate is safe.
            miss,sale=iv.mpf(old[stock]),iv.mpf(old[stock-1])
            left,right=limits
            for _ in range(43):
                mid=(left+right)/2
                sign=1+b*(iv.mpf(mid)+sale-miss)*(1-q(beta,iv.mpf(mid)))
                if sign.a>0:left=mid
                elif sign.b<0:right=mid
                else:break
            # Sign is positive for p <= miss-sale and decreases through its
            # unique zero thereafter. Clipped endpoint optima also stay inside.
            price=iv.mpf([left,right])
            new.append(outward(miss+(price+sale-miss)*q(beta,price))[1])
        old=new
    return outward(iv.mpf(t)*old[c])[1]

def tree(p,arrays):
    s,c,t = (p[k] for k in ("S","C","T"))
    a,b = p["evaluation_only_beta"]
    code = np.zeros(1,dtype=np.int64)
    stock = np.array([c],dtype=np.int16)
    mass = np.ones(1,dtype=np.float64)
    prices=np.array(p["design"]["prices"])
    prob = 1/(1+np.exp(-(a+b*prices)))
    traversal = hashlib.sha256()
    visits=[]
    revenue = 0.0
    chosen=np.zeros(2,dtype=np.int64)
    for j in range(s*t):
        active = stock>0
        sold_stock = stock[active]-1
        codes=code[active]
        keys,actions=arrays[j]
        state=stock[active].astype(np.int64)*KEY_SCALE+codes
        idx=np.searchsorted(keys,state)
        assert np.array_equal(keys[idx],state)
        present=actions[idx]
        chosen+=np.bincount(present,minlength=2)
        incoming = mass[active]
        yes = incoming*prob[present]
        no = incoming*(1-prob[present])
        traversal.update(np.packbits(active).tobytes())
        traversal.update(present.tobytes())
        visits.append(int(present.size))
        revenue += float(np.sum(yes*prices[present]))
        # Active nodes create the primitive mass-balance equalities for both children.
        # A stockout contributes zero and keeps the same branch until the next season.
        stock=np.concatenate((stock[~active],stock[active],sold_stock))
        mass=np.concatenate((mass[~active],no,yes))
        code=np.concatenate((code[~active],codes+np.asarray(INC)[2*present],codes+np.asarray(INC)[2*present+1]))
        if (j+1)%s==0:stock.fill(c)
    return visits,len(mass),float(mass.sum()),revenue,traversal.hexdigest(),chosen.tolist()

def bounds(p,policy):
    s,c,t = (p[k] for k in ("S","C","T"))
    beta=p["evaluation_only_beta"]
    prices=p["design"]["prices"]
    prob=[q(beta,iv.mpf(x)) for x in prices]
    @lru_cache(None)
    def value(j,stock,code):
        if j==s*t:return iv.mpf(0)
        boundary=(j+1)%s==0
        if stock==0:return value(j+1,c if boundary else 0,code)
        action=policy[j][stock*KEY_SCALE+code]
        sale=prices[action]+value(j+1,c if boundary else stock-1,code+INC[2*action+1])
        miss=value(j+1,c if boundary else stock,code+INC[2*action])
        return prob[action]*sale+(1-prob[action])*miss
    # Every possible continuous price lies in a cell. Logistic demand decreases in p.
    # Use the right price endpoint and left purchase-probability endpoint.
    def rate_upper(theta):
        return max(outward(iv.mpf(k+1)/32*q(theta,iv.mpf(k)/32))[1] for k in range(8,512))
    upper = min(iv.mpf(p["price_bounds"][1])*c*t,iv.mpf(rate_upper(beta))*s*t)
    ub=[p["beta_box"][0][1],p["beta_box"][1][1]]
    lb=[p["beta_box"][0][0],p["beta_box"][1][0]]
    # Eq (4). For inventory one, the remaining opportunity cost is at most
    # (S-1) times the one-period upper envelope. Verify endpoint derivative signs.
    lo,hi=p["price_bounds"]
    derivative_lo=1+lo*lb[1]*(1-q(lb,iv.mpf(lo)))
    derivative_hi=1+(iv.mpf(hi)-(s-1)*iv.mpf(rate_upper(ub)))*ub[1]*(1-q(ub,iv.mpf(hi)))
    if derivative_lo.a<=0 or derivative_hi.b>=0:
        raise ValueError("Source price-interiority condition is not certified")
    witness=outward(value(0,c,0))
    value.cache_clear()
    return witness,min(outward(upper)[1],clairvoyant_upper(s,c,t,beta,p["price_bounds"]))

def solve(p):
    iv.dps=40
    s,c,t=(p[k] for k in ("S","C","T"))
    policy,arrays,optimum,_=optimize(s,c,t,p["design"])
    visits, leaves, mass, realized, digest,chosen=tree(p,arrays)
    n=sum(visits)
    expected=sum(comb(s,k) for k in range(c+1))**t
    threshold={"small":100,"medium":10000,"large":1000000}[p["id"].split("_")[0]]
    assert expected==leaves==n+1 and n>=threshold and abs(mass-1)<1e-12
    witness, upper=bounds(p,policy)
    # Independent forward propagation under each public design type. Neither type
    # touches the policy computation on these two audit passes.
    conditional=[]
    for support in p["design"]["parameter_support_exp"]:
        check=dict(p,evaluation_only_beta=[np.log(float(Fraction(*pair))) for pair in support])
        conditional.append(tree(check,arrays)[3])
    assert abs(sum(conditional)/2-float(optimum))<1e-11 and min(chosen)>0
    assert witness[0]-1e-11<=realized<=witness[1]+1e-11 and upper>=witness[1]>0
    return {"id":p["id"],"decision_price_variables":n,"reach_mass_variables":2*n,
            "variables":3*n,"constraints":2*n,"threshold":threshold,
            "model_scope":"fixed-horizon original adaptive policy tree; beta private to evaluator",
            "counts_scope":"positive-stock distinct observable prefixes only; budget, bound, terminal and fixed-root rows excluded",
            "constraints_definition":"one flow equality per child using the conditional sale or no-sale probability",
            "expanded_price_decisions_by_period":visits,"terminal_histories":leaves,
            "raw_traversal_price_sha256":digest,"terminal_probability":mass,
            "feasible_policy_expected_revenue_enclosure":witness,"independent_forward_evaluation":realized,
            "finite_model":"Bayes optimum with the two declared design types and two prices, exhaustive over all nonanticipating policies",
            "finite_bayes_optimum_fraction":str(optimum),"finite_bayes_optimum":float(optimum),
            "verification_per_prior_type_forward_values":conditional,
            "reachable_price_selections_by_price":chosen,
            "optimized_information_states_including_alternative_price_histories":sum(map(len,policy)),
            "full_problem_lower_bound":witness[0],"full_problem_upper_bound":upper,
            "global_optimum_proven":False,"verified":True}
