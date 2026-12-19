from fractions import Fraction as F

import numpy as np

def require(ok, message):
    if not ok:
        raise ValueError(message)

def positive(x):
    return max(x, F(0))

def number(x):
    return {"fraction": str(x), "decimal": float(x)}

def interval(lo, hi):
    require(lo <= hi, "reversed interval")
    return {"lower": number(lo), "upper": number(hi)}

def pil_certificate(target, masses, h, b):
    """Bound a fixed policy's infinite average by exact extrema of its one-step bias residual."""
    mu=sum(k*pi for k,pi in enumerate(masses))
    S=target+mu
    require(target>0 and S>=2 and (S*48).denominator==1,"supported interval mesh")
    n=int(S*48); grid=[F(k,48) for k in range(n+1)]
    def transition(x,d):
        order=target-sum(pi*positive(x-k) for k,pi in enumerate(masses))
        require(order>=0,"negative PIL order")
        new=positive(x-d)+order
        require(0<=new<=S,"invariant interval")
        return new
    def charge(x):
        return sum(pi*(h*positive(x-k)+b*positive(k-x)) for k,pi in enumerate(masses))
    mesh=np.array(list(map(float,grid)))
    # Floating iteration proposes a bias function only. The final proof uses its rationalized coordinates.
    mapping=np.array([[float(transition(x,d)) for x in grid] for d in range(3)])
    cost=np.array([float(charge(x)) for x in grid]);v=np.zeros(len(grid))
    for _ in range(110):
        v=cost+sum(float(pi)*np.interp(ms,mesh,v) for pi,ms in zip(masses,mapping))
        v-=v[0]
    ticks=[int(round(x*10**9)) for x in v]; bias=[F(i,10**9) for i in ticks]
    def value(x):
        k=min(int(x*48),n-1); a=x*48-k
        return (1-a)*bias[k]+a*bias[k+1]
    knots=set(grid)
    for left,right in zip((F(0),F(1),F(2)),(F(1),F(2),S)):
        if left==right: continue
        for d in range(3):
            xl,xr=transition(left,d),transition(right,d)
            if xl!=xr:
                for k in grid:
                    if min(xl,xr)<k<max(xl,xr):
                        knots.add(left+(right-left)*(k-xl)/(xr-xl))
    residual=[]
    for x in knots:
        nxt=[transition(x,d) for d in range(3)]
        require(sum(pi*y for pi,y in zip(masses,nxt))==target,"conditional projection")
        continuation=sum(pi*value(y) for pi,y in zip(masses,nxt))
        residual.append(charge(x)+continuation-value(x))
    lo,hi=min(residual),max(residual)
    # Telescoping the bounded bias along the true chain sandwiches the infinite average.
    result=dict(target=number(target),cost_interval=interval(lo,hi),mesh_step="1/48",bias_denominator=10**9,bias_numerators=ticks,
                rational_breakpoints=len(knots),invariant_stock_interval=["0",str(S)])
    return lo,hi,result

def solve20(a):
    index=int(a['case'].split('_')[1])-1
    masses=[F(19,100)+F(35,1000)*index,F(37,100)-F(25,1000)*index,F(44,100)-F(1,100)*index]
    discrepancy=max(abs(x-y) for x,y in zip(masses,a['masses']))
    require(a['lead_time']==1 and a['demand']==[0,1,2] and discrepancy<F(1,10**15) and sum(masses)==1,"generator probabilities or lead time")
    mu=sum(i*q for i,q in enumerate(masses));h,b=a['holding'],a['lost']
    lower=min(sum(q*(h*positive(F(x-i))+b*positive(F(i-x))) for i,q in enumerate(masses)) for x in range(3))
    options=[pil_certificate(F(s)-mu,masses,h,b) for s in (2,3,4)]
    lo,hi,cert=min(options,key=lambda row:row[1])
    require(lower<=hi<b*mu,"improved on no-order policy")
    return dict(scope="Original Section 3 all admissible policies and Section 6.2 fixed-PIL target cost rates, infinite horizon and tau=1; Eq.(4) solves for an admissible policy in both.",
                policy={"rule":"After receipt and before demand, order q = U - sum_d Pr(d) max(I-d,0) for delivery next period. Start empty.","inputs":"Observed inventory and known input demand law.","target":cert['target']},
                exact_demand_masses=list(map(str,masses)),max_decimal_discrepancy=str(discrepancy),probability_source="Original generator lost_spec exact decimal coefficients; the printed JSON decimals are checked within 1e-15.",
                cost_interval=interval(lo,hi),global_optimum_interval=interval(lower,hi),suboptimality_interval=interval(F(0),hi-lower),zero_order_exact_cost=number(b*mu),
                tested_targets=[{"target":x[2]["target"],"cost_interval":x[2]["cost_interval"]} for x in options],certificate=cert,
                proof="On [0,U+mean] the order and next-stock maps are continuous piecewise affine and q>=0. The conditional expected next stock is U. For the serialized interpolated bias v, residual c+Pv-v is affine between grid nodes, demand knots and inverse images of grid nodes. Its exact rational min/max bound the original infinite average by telescoping. The newsvendor lower bound holds for all original policies.",
                scope_limit="No artificial order grid or finite horizon is imposed on operations. Only a finite number of feasible U candidates were searched; global optimality is not claimed.")
