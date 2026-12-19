from fractions import Fraction
import numpy as np
def verify(x,p,history):
    legs=x["legs"];v=x["tank_ticks"];fuel=np.arange(v+1,dtype=object);den=1
    prev={};nv=nc=0;ok=True
    rules=p["witness"]["thresholds"]
    if len(rules)!=len(legs):return {"passed":False}
    for t in reversed(range(len(legs))):
        atoms=legs[t];dmax=max(z[0] for z in atoms)
        prices=[x["first_price_ticks"]] if t==0 else sorted(set(z[1] for z in legs[t-1]))
        choices=dict(rules[t]);ok &= sorted(choices)==prices and sum(z[2] for z in atoms)==4
        costs=np.zeros(v-dmax+1,dtype=object)
        if prev:
            for d,s,m in atoms:costs+=m*prev[s][dmax-d:v+1-d]
        den*=4
        statevalues={}
        for s in prices:
            g=costs+s*den*x["fuel_unit"]*fuel[dmax:]
            best=np.minimum.accumulate(g[::-1])[::-1]
            post=np.maximum(np.arange(v+1),choices[s])
            ok &= bool(np.all(post<=v) and np.all(post>=dmax) and np.array_equal(g[post-dmax],best[np.maximum(0,np.arange(v+1)-dmax)]))
            statevalues[s]=best[np.maximum(0,np.arange(v+1)-dmax)]-s*den*x["fuel_unit"]*fuel
            ok &= bool(np.all(np.diff(statevalues[s],2)>=0))
            if t==0:
                nv+=1;nc+=v-max(dmax,x["initial_fuel_ticks"])+1
            else:
                nv+=v+1;nc+=sum(v-max(dmax,j)+1 for j in range(v+1))
        prev=statevalues
    exact=Fraction(prev[x["first_price_ticks"]][x["initial_fuel_ticks"]],den*x["price_denominator"])
    ok=bool(ok and Fraction(p["witness"]["expected_cost_exact"])==exact and float(exact)==p["value"]==p["lower_bound"]==p["upper_bound"]
            and nv==x["variables"] and nc==x["constraints"] and p["claim"]=="original_optimal")
    return dict(passed=ok,issues=[] if ok else ["Threshold violates an original Bellman inequality or endpoint"],value=float(exact),variables=nv,constraints=nc)

