from fractions import Fraction
from math import gcd
import numpy as np

def make_instance(base,instance_id,seed,target):
    p=base["parameters"]
    cap=int(p["tank_capacity"]);init=int(p["initial_state"]["arrival_fuel"])
    unit=gcd(cap,init)
    raw=p["transition_pair_laws"]
    for law in raw:
        for a in law["atoms"]:unit=gcd(unit,int(a["consumption"]))
    if target>=1000000:unit=1
    v=cap//unit;initial=init//unit
    source_price=int(Fraction(str(p["initial_state"]["price"]))*4096)
    rows=[];prices=[source_price];nv=nc=0
    while len(rows)<len(raw) or nv<target or nc<target:
        t=len(rows);rep=t//len(raw);atoms=[]
        for j,a in enumerate(raw[t%len(raw)]["atoms"]):
            d=int(a["consumption"])//unit
            if target>=1000000:d+=(t+seed+j)%3
            quote=Fraction(str(a["next_price"]))*4096+((rep*(13+t%7))%45)*512
            assert quote.denominator==1
            atoms.append([d,int(quote),int(Fraction(str(a["mass"]))*4)])
        worst=max(a[0] for a in atoms)
        assert 0<worst<=v and sum(a[2] for a in atoms)==4
        if t==0:nv+=1;nc+=v-max(initial,worst)+1
        else:
            nv+=len(prices)*(v+1)
            nc+=len(prices)*((worst+1)*(v-worst+1)+(v-worst)*(v-worst+1)//2)
        rows.append(atoms);prices=sorted(set(a[1] for a in atoms))
    return dict(id=instance_id,target=target,variables=nv,constraints=nc,tank_ticks=v,fuel_unit=unit,initial_fuel_ticks=initial,
                first_price_ticks=source_price,price_denominator=4096,legs=rows,seed=seed)

def advance(x,history):
    v=x["tank_ticks"];unit=x["fuel_unit"];legs=x["legs"]
    grid=np.arange(v+1,dtype=object);later={}
    den=1;rules=[]
    for t in range(len(legs)-1,-1,-1):
        atoms=legs[t];worst=max(d for d,s,m in atoms)
        after=grid[worst:];continuation=np.zeros(len(after),dtype=object)
        if later:
            for d,s,m in atoms:continuation+=m*later[s][worst-d:v-d+1]
        den*=4
        prices=[x["first_price_ticks"]] if t==0 else sorted({a[1] for a in legs[t-1]})
        cur={};line=[]
        for s in prices:
            cost=s*unit*den
            objective=cost*after+continuation
            threshold=worst+int(np.argmin(objective));line.append([s,threshold])
            post=np.maximum(np.arange(v+1),threshold)
            cur[s]=objective[post-worst]-cost*grid
        rules.append(line);later=cur
    exact=Fraction(later[x["first_price_ticks"]][x["initial_fuel_ticks"]],den*4096)
    value=float(exact)
    return dict(operation="finish",result=dict(value=value,sense="min",claim="original_optimal",lower_bound=value,upper_bound=value,
        witness=dict(expected_cost_exact=str(exact),thresholds=list(reversed(rules))),
        proof="Integer-shifted convex piecewise-linear continuation functions have knots at fuel ticks. The minimal postpurchase level minimizes price times fuel plus continuation; the optimal action raises existing stock to this threshold if needed. Linear interpolation gives the same continuous-purchase optimum."))

