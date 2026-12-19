from fractions import Fraction as F
from math import exp
import numpy as np
W=1<<22
def ratio(z):return F(int(z[0]),int(z[1]))
def weights(D,v,dt,up):
    gross=[1/up,F(1),up];out=[]
    for i in range(3):
        y,z=[gross[j] for j in range(3) if j!=i]
        out.append(round(W*(2-D+dt*v-y-z+D*y*z)/((gross[i]-y)*(gross[i]-z))))
    assert min(out)>0 and sum(out)<=W
    return out
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];law=p["path_law"]["probability_measure"];T=p["T"];dt=F(str(p["delta"]));up=ratio(law["stock_up_ratio"])
    cells={"small":1,"medium":2,"large":4}[instance_id.split("_")[0]]
    def centers(interval):
        lo,hi=map(ratio,interval)
        return [lo+(hi-lo)*F(2*i+1,2*cells) for i in range(cells)]
    ww=[]
    for rd in law["rate_discount_intervals"]:
        for vr in law["variance_intervals"]:
            ww.append([weights(d,v,dt,up) for d in centers(rd) for v in centers(vr)])
    t0=weights(F(exp(-float(dt)*p["initial_state"][2])),F(str(p["initial_state"][1])),dt,up)
    prod=np.kron(law["rate_transition_integer_rows"],law["variance_transition_integer_rows"]).tolist()
    strike=F(str(p["strike"]));strike+=(1 if strike<100 else -1)*F(1+seed%31,128)
    return dict(id=instance_id,target=target,seed=seed,T=T,subdivisions=cells,variables=1+9*cells*cells*(T*T-1),
                constraints=1+9*cells*cells*((T-1)**2-1),W=W,step_weights=ww,root_weights=t0,regime_products=prod,
                root_regime=3*law["initial_rate_and_variance_regimes"][0]+law["initial_rate_and_variance_regimes"][1],
                dividends=law["dividend_date_indices"],dividend=str(ratio(law["dividend_fraction_of_pre_price"])),
                up=str(up),spot=str(p["initial_state"][0]),strike=str(strike))
def advance(x,history):
    T=x["T"];up=F(x["up"]);K=F(x["strike"]);spot=F(x["spot"]);div=1-F(x["dividend"])
    unit=K.denominator*spot.denominator*(up.numerator*up.denominator)**T*div.denominator**len(x["dividends"])
    ss=x["subdivisions"]**2;den=x["W"]*10000*ss
    prod=np.array(x["regime_products"],dtype=object);wt=np.array(x["step_weights"],dtype=object)
    def payoff(t):
        factor=spot*div**sum(z<=t for z in x["dividends"])*up**(-t)
        row=[]
        for j in range(2*t+1):
            value=(K-factor)*unit
            assert value.denominator==1
            row.append(int(value));factor*=up
        return np.array(row,dtype=object)
    term=np.maximum(0,payoff(T));reg=np.repeat((ss*term)[:,None],9,axis=1)
    policies={};scale=1
    for t in range(T-1,0,-1):
        mixed=reg@prod.T;sz=2*t+1
        wait=sum(mixed[z:z+sz,:,None]*wt[None,:,:,z] for z in range(3))
        scale*=den;ex=(payoff(t)*scale)[:,None,None]
        take=ex>=wait
        policies[str(t)]=np.packbits(take.ravel()).tobytes().hex()
        reg=np.maximum(ex,wait).sum(axis=2)
    mixed=reg@prod[x["root_regime"]]
    wait=sum(v*w for v,w in zip(mixed,x["root_weights"]))
    ex=payoff(0)[0]*scale*den
    q=F(max(ex,wait),unit*scale*den)
    return dict(operation="finish",result=dict(value=float(q),lower_bound=float(q),upper_bound=float(q),sense="max",claim="finite_optimal",
        witness=dict(exercise_bits_by_date=policies,exercise_at_root=bool(ex>=wait),at_maturity="exercise if stock <= strike",expected_exact=str(q)),
        proof="Backward induction applies the date's discounted stock weights and two regime transitions before taking the better of exercise and waiting. All finite-kernel arithmetic and action comparisons are exact."))

