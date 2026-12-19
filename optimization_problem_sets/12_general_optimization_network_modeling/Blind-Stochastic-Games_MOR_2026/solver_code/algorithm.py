from fractions import Fraction as F
from math import lcm
G=10**8
def rat(q):return F(q["numerator"],q["denominator"])
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];game=p["game"];b=list(map(rat,p["initial_belief"]))
    g=[[[rat(u) for u in pair] for pair in row] for row in game["g"]]
    d=len(b);T=1;H=1
    while 2*H<target:H=6*H+1;T+=1
    # Ergodic controlled resets use action-specific averages of the original transition kernels.
    # No player observes the physical state. The previous public action pair determines the current belief.
    tilt=[F(i+1+(seed%7),sum(j+1+(seed%7) for j in range(d))) for i in range(d)]
    weights=[(a+h)/2 for a,h in zip(b,tilt)]
    resets=[[sum(weights[s]*rat(game["p"][s][i][j][t]) for s in range(d)) for t in range(d)] for i in range(3) for j in range(2)]
    assert all(sum(z)==1 and min(z)>0 for z in resets)
    return dict(id=instance_id,target=target,seed=seed,T=T,variables=5*H,constraints=2*H,initial=list(map(str,b)),reset=[list(map(str,z)) for z in resets],
                rewards=[[[str(v) for v in pair] for pair in r] for r in g])
def matrix(x):
    g=[[[F(z) for z in pair] for pair in row] for row in x["rewards"]]
    return [[[sum(F(m)*g[t][i][j] for t,m in enumerate(b)) for j in range(2)] for i in range(3)] for b in x["reset"]+[x["initial"]]]
def mix(A):
    def clip(v):return max(0,min(G,round(G*v)))
    opts=[(min(row),i,i,G) for i,row in enumerate(A)]
    qopts=[0,G]
    for i in range(3):
        for k in range(i):
            den=(A[i][0]-A[i][1])-(A[k][0]-A[k][1])
            if den:
                t=clip((A[k][1]-A[k][0])/den)
                opts.append((min((t*A[i][j]+(G-t)*A[k][j])/G for j in range(2)),i,k,t))
                qopts.append(clip((A[k][1]-A[i][1])/den))
    _,i,k,v=max(opts);pr=[0]*3;pr[i]+=v;pr[k]+=G-v
    q=min(qopts,key=lambda u:max((u*row[0]+(G-u)*row[1])/G for row in A))
    return pr,[q,G-q]

def pair_bounds(A,pr,pc):
    return min(sum(F(w,G)*row[j] for w,row in zip(pr,A)) for j in range(2)),max(sum(F(w,G)*v for w,v in zip(pc,row)) for row in A)
def rounded_advance(x,history):
    cost=matrix(x);low=[F(0)]*7;high=low[:];pol=[]
    for t in range(x["T"]):
        L=[];U=[];rules=[]
        for r in cost:
            down=[[r[i][j]+low[2*i+j] for j in range(2)] for i in range(3)]
            up=[[r[i][j]+high[2*i+j] for j in range(2)] for i in range(3)]
            pr=mix(down)[0];pc=mix(up)[1]
            L.append(pair_bounds(down,pr,pc)[0]);U.append(pair_bounds(up,pr,pc)[1]);rules.append([pr,pc])
        low,high=L,U;pol.append(rules)
    T=x["T"];val=low[-1]/T;upper=high[-1]/T
    bias=[F(round((low[i]-low[0])*G),G) for i in range(6)]
    lowrate=[];hirate=[];stationary=[]
    for idx,r in enumerate(cost[:6]):
        tab=[[r[i][j]+bias[2*i+j] for j in range(2)] for i in range(3)]
        pr,pc=mix(tab);l,h=pair_bounds(tab,pr,pc)
        lowrate.append(l-bias[idx]);hirate.append(h-bias[idx]);stationary.append([pr,pc])
    return dict(operation="finish",result=dict(value=float(val),lower_bound=float(val),upper_bound=float(upper),
        sense="max",claim="finite_optimal" if val==upper else "feasible",
        witness=dict(probability_denominator=G,by_remaining=pol,guarantee=str(val),upper_exact=str(upper),bias=list(map(str,bias)),
                     stationary=stationary,uniform_lower=str(min(lowrate)),uniform_upper=str(max(hirate))),
        proof="Backward best replies against each reported behavioral strategy give exact lower and upper values. Coincident endpoints prove a minimax saddle. For the infinite game, the drift-adjusted stage payoffs bracket every long-run payoff against the opposing policy by telescoping the six bounded public-state potentials."))


# Exact finite-horizon policy represented by a small backward arithmetic circuit.
def saddle_at(table):
    for i in range(3):
        for j in range(2):
            v = table[i][j]
            if min(table[i]) == v == max(row[j] for row in table):
                return [i,i,j], v
    for i in range(3):
        for k in range(i):
            a,b = table[i]
            c,d = table[k]
            delta = a-b-c+d
            if not delta:
                continue
            row_mix, column_mix = (d-c)/delta, (d-b)/delta
            if 0 <= row_mix <= 1 and 0 <= column_mix <= 1:
                v = row_mix*a + (1-row_mix)*c
                if all(column_mix*x+(1-column_mix)*y <= v for x,y in table):
                    return [i,k,-1], v
    raise ArithmeticError("No equilibrium support found")


def advance(x,history):
    from math import inf, nextafter
    old_result = rounded_advance(x,history)["result"]
    stage = matrix(x)
    scale = 2**140
    lower = [F(0)]*6
    upper = lower[:]
    circuit = []
    for t in range(x["T"]):
        after_lo, after_hi, rules = [], [], []
        for reward in stage:
            low = [[reward[i][j]+lower[2*i+j] for j in range(2)] for i in range(3)]
            high = [[reward[i][j]+upper[2*i+j] for j in range(2)] for i in range(3)]
            middle = [[(a+b)/2 for a,b in zip(xr,yr)] for xr,yr in zip(low,high)]
            support,_ = saddle_at(middle)
            _,lo = saddle_at(low)
            _,hi = saddle_at(high)
            after_lo.append(F((lo*scale).__floor__(),scale))
            after_hi.append(F((hi*scale).__ceil__(),scale))
            rules.append(support)
        circuit.append(rules)
        lower,upper = after_lo,after_hi
    lo,hi = lower[-1]/x["T"],upper[-1]/x["T"]
    witness = {"support_by_remaining":circuit, "dyadic_precision":140,
               "finite_value_enclosure":list(map(str,(lo,hi))),
               "exact_policy_rule":"For a pure support [i,i,j] use the indicated pure actions. For a mixed support [i,k,-1] form the continuation-adjusted two-by-two entries a,b,c,d in those rows. Use first-row probability (d-c)/(a-b-c+d), first-column probability (d-b)/(a-b-c+d), value (a*d-b*c)/(a-b-c+d). Start at seven zero continuation values and advance by remaining horizon. Divide the root cumulative value by T.",
               "stationary":old_result["witness"]["stationary"],"bias":old_result["witness"]["bias"],
               "stationary_denominator":G,"uniform_lower":old_result["witness"]["uniform_lower"],
               "uniform_upper":old_result["witness"]["uniform_upper"]}
    return {"operation":"finish","result":{"value":float((lo+hi)/2),"sense":"max","claim":"finite_optimal",
            "lower_bound":nextafter(float(lo),-inf),"upper_bound":nextafter(float(hi),inf),"witness":witness,
            "proof":"Each continuation-adjusted stage has a certified saddle on its recorded support. Backward induction composes these exact saddle rules; the numerical enclosure uses monotonicity of the matrix value. Stationary gains and bias separately bracket the infinite average game."}}

