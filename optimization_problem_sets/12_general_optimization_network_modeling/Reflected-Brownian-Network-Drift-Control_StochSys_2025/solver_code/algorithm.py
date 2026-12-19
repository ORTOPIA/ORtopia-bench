import numpy as np
from fractions import Fraction as F
from math import lcm,sqrt,exp
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];b=p["derived"];d=b["state_dimension"];k=2*d
    level=k;edges=k;T=1
    while d*edges<target or T<3:T+=1;level*=k;edges+=level
    cov=np.array(b["covariance_matrix"])
    L=np.linalg.cholesky(cov)
    eps=np.rint(64*sqrt(d)*L.T).astype(np.int64)
    shocks=np.concatenate((eps,-eps))
    route=[F(float(-q[0])) for q in b["reflection_matrix"][1:]]
    pd=lcm(*(u.denominator for u in route)) if route else 1
    low=np.ceil(np.array(b["action_lower"])*64).astype(np.int64)
    high=np.floor(np.array(b["action_upper"])*64).astype(np.int64)
    assert np.all(low<high) and not any(p["boundary_penalty_coefficients"])
    moderate=np.minimum(high,low+np.maximum(1,(high-low)*(7+seed%5)//64))
    return dict(id=instance_id,target=target,seed=seed,variables=d*edges+sum(k**j for j in range(T)),constraints=d*edges,
                d=d,T=T,shocks=shocks.tolist(),route=[int(q*pd) for q in route],pd=pd,lo=low.tolist(),hi=moderate.tolist(),
                holding=np.rint(np.array(p["holding_cost_coefficients"])*1024).astype(int).tolist(),
                intervention=np.rint(np.array(p["action_cost_coefficients"])*1024).astype(int).tolist(),
                initial=np.rint(np.array(p["initial_state"])*64*pd).astype(int).tolist(),beta256=round(256*exp(-p["discount_rate"])),
                covariance_max_error=float(np.max(np.abs(shocks.T@shocks/(k*64**2)-cov))))
def advance(x,history):
    d=x["d"];T=x["T"];k=2*d;pd=x["pd"];gamma=x["beta256"];M=k*256
    eps=np.array(x["shocks"],dtype=np.int64)*pd;route=np.array(x["route"],dtype=np.int64)
    actions=[np.array(x[q],dtype=np.int64) for q in ("lo","hi")]
    h=np.array(x["holding"]);c=np.array(x["intervention"])
    def tree(Z,t):
        count=len(Z)
        if t==T:return (Z@h).astype(object),np.zeros((count,0),dtype=np.uint8)
        candidates=[];rules=[]
        for a in actions:
            raw=Z[:,None,:]+eps[None,:,:]-pd*a
            upstream=np.maximum(0,-raw[:,:,0]);assert not (upstream%pd).any()
            raw[:,:,1:]-=(upstream//pd)[:,:,None]*route
            nextstate=np.maximum(raw,0).reshape(-1,d)
            value,policy=tree(nextstate,t+1)
            cost=((Z@h+pd*int(a@c)).astype(object)*M**(T-t)+gamma*value.reshape(count,k).sum(axis=1))
            candidates.append(cost);rules.append(policy.reshape(count,-1))
        take=candidates[1]<candidates[0]
        return np.minimum(*candidates),np.concatenate((take[:,None],np.where(take[:,None],rules[1],rules[0])),axis=1)
    val,pol=tree(np.array([x["initial"]],dtype=np.int64),0)
    exact=F(val[0],64*pd*1024*M**T)
    return dict(operation="finish",result=dict(value=float(exact),lower_bound=float(exact),upper_bound=float(exact),sense="min",claim="finite_optimal",
        witness=dict(policy_bits=np.packbits(pol.ravel()).tobytes().hex(),exact=str(exact)),
        proof="Bellman induction compares both admissible drift vectors before revealing the next cubature increment. The feed-forward Skorokhod projection is triangular. The final-stage continuation is one holding charge. Integer scaling makes all comparisons exact."))

