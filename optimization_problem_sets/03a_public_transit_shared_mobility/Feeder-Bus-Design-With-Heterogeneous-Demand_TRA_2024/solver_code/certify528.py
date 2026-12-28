"""Rigorous real-domain enclosures for P0528. No optimizer calls or floats in proof arithmetic.

Use fractions for the decimal parameters and polynomial coefficients. Directed
integer square roots bound the only irrational node evaluations. The integration
rule is verified by its moments, independent of the algorithm used to make it.
See continuous_certificate.md for the inequalities and domain of the argument.
"""
from fractions import Fraction as F
from math import comb, isqrt
from functools import lru_cache

OPTIMIZER = {
    "representation": "unique_positive_stationary_root_v1",
    "coefficients": "continuous_certificate.md, equations (1)-(15), (D1)-(D2), k=bus*tau0",
    "at_each_x": {
        "t": "sqrt((c+e*S)/(b+d*S))",
        "g": "a*S/(b*t+c)",
        "h": "t*g",
        "F": "(1/h+1/g)/S",
        "S": "unique positive root of (b+d*S)*S*h^2 = r+k*integral_0^W sqrt(M/(N+k*F)) dy"
    },
    "controls": {"S_I":"S", "H_Ip":"h", "H_Id":"g", "B":"sqrt((N+k*F)/M)"}
}

Q = 10**32
R = 4
MAG = 10**6
NY = 48
DELTA = F(1,10**6)
SCOPE = "continuous_spatial_design_fixed_capacity"
BASIS = "tensor_Bernstein_coefficients_x_over_L_y_over_W"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def rat(x):
    return F(str(x))


def floor(z):
    return z.numerator // z.denominator


def ceil(z):
    return -floor(-z)


def fixed(n, digits):
    sign = "-" if n<0 else ""
    a,b = divmod(abs(n),10**digits)
    return f"{sign}{a}.{b:0{digits}d}"


def check_rule():
    require(len(RULE)==28 and sum(w for t,w in RULE)==Q and
            all(-Q<t<Q and w>0 for t,w in RULE), "Bad integration rule")
    # Errors on normalized moments of t in [-1,1]. All comparisons are rational.
    for k in range(56):
        actual = F(sum(w*t**k for t,w in RULE), Q**(k+1))
        require(abs(actual-F(int(k%2==0),k+1)) <= F(1,10**30), "Moment mismatch")


def basis(t, d):
    return [comb(d,i)*t**i*(1-t)**(d-i) for i in range(d+1)]


def poly(c,t):
    z=0
    for v in reversed(c):
        z=z*t+v
    return z


def variation(seq,radius):
    # On a disk about ANY real center in [0,1], via Bernstein derivatives.
    d=len(seq)-1
    total=0
    for k in range(1,d+1):
        seq=[b-a for a,b in zip(seq,seq[1:])]
        total+=comb(d,k)*max(map(abs,seq))*radius**k
    return total


@lru_cache(None)
def y_rule(m):
    # Precompute exact nonnegative Bernstein weights of degrees m-1 and m.
    out=[]
    for i in range(NY):
        for t,w in RULE:
            v=F((2*i+1)*Q+t,2*NY*Q)
            def row(d):
                n=v.numerator
                b=v.denominator
                return ([comb(d,j)*n**j*(b-n)**(d-j) for j in range(d+1)],b**d)
            out.append((*row(m-1),*row(m),w))
    return out


# Cauchy bound for a function bounded by MAG on |t|<=4. Includes
# both truncation tails and all errors in the first 56 moments.
E = MAG*(F(2,3*R**55)+F(2,10**30))


def stop_integrals(M,N,W):
    # M and N here are Bernstein ordinates of M and N+kF, respectively.
    # Rounding each ordinate down, then the convex sum, loses <2/Q.
    m=[floor(t*Q) for t in M]
    n=[floor(t*Q) for t in N]
    require(min(m)>0 and min(n)>0,"Vanishing stop coefficients")
    vl=vh=zl=zh=0
    for wi,di,wj,dj,w in y_rule(len(m)):
        u=sum(a*b for a,b in zip(m,wi))//di
        v=sum(a*b for a,b in zip(n,wj))//dj
        vl+=w*isqrt(u*v)
        vh+=w*(1+isqrt((u+2)*(v+2)))
        zl+=w*isqrt((Q*Q*u)//(v+2))
        zh+=w*(1+isqrt((Q*Q*(u+2))//v))
    scale=W/(NY*Q*Q)
    return (2*(vl*scale-W*E),2*(vh*scale+W*E),
            zl*scale-W*E,zh*scale+W*E)


def input_data(instance):
    require(instance["scope"]==SCOPE and instance["demand_encoding"]==BASIS
            and instance["optimization_direction"]=="min","Continuous problem expected")
    p=instance["parameters"]
    names=("region_length region_width walking_speed bus_cruise_speed trunk_headway "
           "fixed_stop_time alighting_time boarding_time bus_capacity value_of_time "
           "minimum_feeder_headway maximum_feeder_headway")
    L,W,v,vi,ht,t0,ta,tb,K,theta,low,high=(rat(p[k]) for k in names.split())
    rates={k:rat(a) for k,a in p["capacity_rate_coefficients"].items()}
    bus=(rates["a_m"]+rates["b_m"]*K)/theta+rates["c_m"]
    km=(rates["a_v"]+rates["b_v"]*K)/theta
    k=bus*t0
    require(rat(p["stop_cost_rate"])==0 and 1<=L<=4 and 1<=W<=3 and 1<=v<=5
            and vi>=5 and 0<ht<=F(1,5) and 0<low<high and K>0 and theta>0
            and 0<t0<=F(1,100) and 0<=ta<=F(1,100) and 0<=tb<=F(1,100)
            and 0<bus<=10 and 0<=km<=1 and F(1,1000)<=k<=F(1,10),
            "Input outside this proof's coefficient envelope")
    nets=[[[rat(a) for a in row] for row in p[key]]
          for key in ("collection_demand","distribution_demand")]
    nx=len(nets[0])
    m=len(nets[0][0])
    require(1<=nx<=6 and 1<=m<=6 and all(len(net)==nx and all(
        len(row)==m and all(50<=z<=500 for z in row) for row in net)
        for net in nets),"Unsupported demand coefficients")
    # Integrals of (x+y)lambda and lambda on the rectangle, by Bernstein moments.
    masses=[L*W*sum(map(sum,net))/(nx*m) for net in nets]
    travel=L*W*sum(z*(L*(i+1)/(nx+1)+W*(j+1)/(m+1))
                   for net in nets for i,row in enumerate(net)
                   for j,z in enumerate(row))/(nx*m*vi)
    constant=(travel+bus*(ta+tb)*sum(masses)+
              (rat(p['feeder_to_trunk_transfer_delay'])+ht/2)*masses[0]+
              rat(p['trunk_to_feeder_transfer_delay'])*masses[1])
    return L,W,v,ht,t0,ta,tb,K,low,high,km+bus/vi,k,nets,constant


def certificate(instance, witness):
    check_rule()
    L,W,v,ht,t0,ta,tb,K,low,high,rate,k,nets,fixed_cost=input_data(instance)
    require(set(witness)=={"panels","representation","coordinate","order","stop_rule"}
            and witness["representation"]=="local_power_series_and_analytic_stop_spacing_v1"
            and witness["order"]==["S_I","H_Ip","H_Id"]
            and witness["coordinate"]=="t=2*n*x/L-2*i-1, i=min(floor(n*x/L),n-1), ascending coefficients"
            and witness["stop_rule"]=="sqrt((tau0*tail+bus*tau0*(1/H_Ip+1/H_Id)/S_I)/M)",
            "Unexpected policy semantics")
    rows=witness["panels"]
    n=len(rows)
    require(8<=n<=512,"Unsupported panel count for this certificate")
    nx=len(nets[0])
    m=len(nets[0][0])
    # Bound the complex extension separately in each axis with the other axis real.
    for net in nets:
        for col in zip(*net):
            require(variation(col,F(R,2*n))<=min(col)/2,"x disk too wide")
    combined=[[a+b for a,b in zip(row,s)] for row,s in zip(*nets)]
    for row in combined:
        require(variation(row,F(R,2*NY))<=min(row)/2,"y disk too wide")
    max_d_tail=max(variation([t0*W*sum(row[j:])/m for j in range(m+1)],F(R,2*NY))
                   for row in combined)
    line=[[W*sum(row)/m for row in net] for net in nets]
    totals=[0,0]
    max_grad=F(0)
    largest_load=F(0)
    min_margin=high
    min_weight=10**6
    for i,part in enumerate(rows):
        require(len(part)==3 and all(1<=len(z)<=24 for z in part),"Bad polynomial")
        pol=[list(map(rat,c)) for c in part]
        lows=[]; highs=[]
        for j,c in enumerate(pol):
            r=sum(abs(z)*R**d for d,z in enumerate(c) if d)
            re=sum(abs(z) for z in c[1:])
            require(r<=c[0]/10 and c[0]-r>=(F(1,10) if j==0 else F(1,25))
                    and c[0]+r<=(F(3,5) if j==0 else F(1,5)), "Control disk too wide")
            lows.append(c[0]-re)
            highs.append(c[0]+re)
        s0,h0,g0=lows
        s1,h1,g1=highs
        require(max_d_tail <= k*(1/h1+1/g1)/(2*s1),"Stop denominator disk too wide")
        center=F(2*i+1,2*n)
        peaks=[sum(a*b for a,b in zip(col,basis(center,nx-1)))+variation(col,F(1,2*n))
               for col in line]
        load=max(s1*h1*peaks[0],s1*g1*peaks[1])*(1+2*DELTA)**2
        margin=min(h0*(1-DELTA)-low,g0*(1-DELTA)-max(low,ht),
                   high-max(h1,g1)*(1+2*DELTA))
        require(load<K and margin>0,"Could not verify strict feasibility on the entire strip")
        largest_load=max(largest_load,load)
        min_margin=min(min_margin,margin)
        min_weight=min(min_weight,(min(line[0])+min(line[1]))*s0/(4*v),
                       min(line[0])*h0/2,min(line[1])*g0/2)
        # Positive weighted averages on each x panel. Round each node outward.
        for node,w in RULE:
            t=F(node,Q)
            x=(2*i+1+t)/(2*n)
            S,h,g=[poly(c,t) for c in pol]
            f1=1/(S*h); f2=1/(S*g); freq=f1+f2
            X=basis(x,nx-1)
            profile=[sum(a*b for a,b in zip(col,X)) for col in zip(*combined)]
            P,D=[sum(a*b for a,b in zip(col,X)) for col in line]
            M=[a/(4*v) for a in profile]
            N=[t0*W*sum(profile[j:])/m+k*freq for j in range(m+1)]
            vl,vh,zl,zh=stop_integrals(M,N,W)
            A=((P+D)/(4*v)+tb*ht*D**2/2)*S
            H=P*h/2
            G=D*g/2
            SH=(ta+tb)*P**2*S*h/2
            SG=ta*D**2*S*g/2
            r=rate*(W+L*x)
            base=A+H+G+SH+SG+r*freq
            totals[0]+=w*floor((base+vl)*Q)
            totals[1]+=w*ceil((base+vh)*Q)
            for z in (r+k*zl,r+k*zh):
                mx=max(abs(A+SH+SG-z*freq),abs(H+SH-z*f1),abs(G+SG-z*f2))
                max_grad=max(max_grad,F(ceil(mx*Q),Q))
    # For each log-gradient, truncate at degree 27. Its square has degree 54.
    # The Legendre norm bound and the certified integration moments enclose
    # its maximum even BETWEEN nodes. See continuous_certificate.md.
    tail=F(MAG,3*R**27)
    moment=F(4*MAG**2,10**30)
    rms=ceil(((max_grad+tail)**2+moment)*Q*Q)
    grad=28*F(1+isqrt(rms),Q)+tail
    require(9*grad<min_weight*DELTA,"Interior root not isolated")
    loss=3*grad**2/min_weight
    lo=fixed_cost + L*(F(totals[0],n*Q*Q)-E-loss)
    hi=fixed_cost + L*(F(totals[1],n*Q*Q)+E)
    require(0<hi-lo<F(1,10**10),"Global enclosure too wide")
    lb=floor(lo*10**12); ub=ceil(hi*10**12)
    require(0<ub-lb<=100,"Rounded enclosure too wide")
    require(F(float(fixed(lb,12)))<=lo and F(float(fixed(ub,12)))>=hi,
            "Binary endpoints do not enclose the optimum")
    return dict(scope=SCOPE,method="log_convex_global_enclosure_v1",
                lower_bound=float(fixed(lb,12)),upper_bound=float(fixed(ub,12)),
                lower_decimal=fixed(lb,12),upper_decimal=fixed(ub,12),
                value_interval_units="hours per operating hour",
                uniform_load_upper=fixed(ceil(largest_load*10**8),8),
                uniform_headway_slack_hours_lower=fixed(floor(min_margin*10**12),12),
                log_gradient_abs_upper=fixed(ceil(grad*10**15),15),
                global_incumbent_loss_upper=fixed(ceil(L*loss*10**20),20),
                inner_solution="unique interior positive scalar root at every x",
                certificate_panels_x=n,certificate_panels_y=NY)

RULE = (
    (-99644249757395444995043639048331, 456214129654725886940807696146),
    (-98130316537087275369455994580783, 1056605629638562987575019049663),
    (-95425928062893819725410183970522, 1645071389115218998881540958527),
    (-91563302639213207386968942332993, 2213646737950211391979393882660),
    (-86589252257439504894225456737969, 2755367283785837271574145911347),
    (-80564137091717917144788595542528, 3263646198349979789669878338775),
    (-73561087801363177202814451029253, 3732310711728438951196594358651),
    (-65665109403886496121989817650674, 4155670861445060919519824912217),
    (-56972047181140171930800328335643, 4528587219651642047109301566839),
    (-47587422495511826103441184766743, 4846532899896495792524450304772),
    (-37625151608907871022135720955609, 5105648378903038490710831925286),
    (-27206162763517807767682635612577, 5302788296142320895520821849841),
    (-16456928213338077128147177789117, 5435559612914706762678575965184),
    (-5507928988403427042651652734188, 5502350650823759814118813280091),
    (5507928988403427042651652734188, 5502350650823759814118813280091),
    (16456928213338077128147177789117, 5435559612914706762678575965184),
    (27206162763517807767682635612577, 5302788296142320895520821849841),
    (37625151608907871022135720955609, 5105648378903038490710831925286),
    (47587422495511826103441184766743, 4846532899896495792524450304772),
    (56972047181140171930800328335643, 4528587219651642047109301566839),
    (65665109403886496121989817650674, 4155670861445060919519824912217),
    (73561087801363177202814451029253, 3732310711728438951196594358651),
    (80564137091717917144788595542528, 3263646198349979789669878338775),
    (86589252257439504894225456737969, 2755367283785837271574145911347),
    (91563302639213207386968942332993, 2213646737950211391979393882660),
    (95425928062893819725410183970522, 1645071389115218998881540958527),
    (98130316537087275369455994580783, 1056605629638562987575019049663),
    (99644249757395444995043639048331, 456214129654725886940807696148),
)


def check_continuous(instance, answer):
    """Verify the candidate directly. The fixed rule and all bounds are replayed."""
    try:
        require(isinstance(answer,dict) and answer.get("scope")==SCOPE and
                answer.get("claim")=="certified_global_interval", "Wrong claim or scope")
        require(answer.get("sense","min")=="min" and answer.get("objective_sense","min")=="min"
                and answer.get("objective_scope", SCOPE)==SCOPE, "Wrong minimization scope")
        require(isinstance(answer.get("witness"),dict), "Missing policy")
        stated=answer.get("optimizer")
        if stated is not None:
            require(stated==OPTIMIZER, "Unrecognized optimal rule")
        proof=certificate(instance,answer["witness"])
        lb,ub=proof["lower_bound"],proof["upper_bound"]
        require(answer.get("lower_bound")==lb and answer.get("upper_bound")==ub,
                "Unverified bounds")
        require(any(j in answer for j in ("value","objective_value")) and
                all(answer.get(j,ub)==ub for j in ("value","objective","objective_value")),
                "Inconsistent certified cost upper endpoint")
        require(answer.get("objective_interval",[lb,ub])==[lb,ub], "Interval mismatch")
        if "proof" in answer:
            require(proof==answer["proof"], "The supplied certificate does not reproduce")
        return dict(passed=True, format_passed=True, feasibility_passed=True, issues=[],
                    value=ub, objective_verified=True, objective_sense="min",
                    verified_objective=ub, objective_scope=SCOPE, scope=SCOPE,
                    objective_interval=[lb,ub], lower_bound=lb, upper_bound=ub,
                    variables="function_space", constraints="pointwise",
                    optimality_scope=("continuous_analytic_rule" if stated else "continuous_global_interval"),
                    optimality_passed=True if stated else None,
                    global_interval_verified=True, exact_optimizer_characterized=True,
                    exact_optimizer_submitted=stated is not None,
                    witness_role="feasible polynomial for the enclosure, not the exact optimizer",
                    check_completed=True, category="global_interval_verified",
                    reason="Continuous optimum enclosed. Witness cost reported by its upper endpoint.")
    except (ArithmeticError, TypeError, ValueError, IndexError, KeyError, AttributeError) as exc:
        return dict(passed=False, feasibility_passed=None, objective_verified=False,
                    optimality_passed=None, reason=str(exc)[:360], issues=[str(exc)[:360]])
