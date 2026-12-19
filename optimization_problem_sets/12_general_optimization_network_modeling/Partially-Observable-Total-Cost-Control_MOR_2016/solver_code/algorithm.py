from fractions import Fraction as F

def make_instance(base,instance_id,seed,target):
    p=base["parameters"];a=len(p["action_space"]);k=len(p["observation_space"])
    depth=1;layer=k;nodes=k
    while nodes<target:
        layer*=a*k;nodes+=layer;depth+=1
    return dict(id=instance_id,seed=seed,target=target,variables=nodes,constraints=a*nodes,depth=depth,
        states=len(p["prior"]),actions=a,signals=k,P=p["state_transition"],Q=p["observation_kernel"],Q0=p["initial_observation_kernel"],
        cost=p["cost"],prior=p["prior"],sensor_noise_numerator=1+seed%13,sensor_noise_denominator=64,
        horizon="Finite lookahead with zero terminal cost. Separately solve and certify the infinite-horizon problem for the same primitives.")
def compile_data(x):
    a=x["actions"];k=x["signals"];d=x["states"]-1
    surv=[[1-F(x["P"][s][b][-1]) for b in range(a)] for s in range(d)]
    reset=[[F(x["P"][0][b][s])/surv[0][b] for s in range(d)] for b in range(a)]
    for s in range(d):
        for b in range(a):
            assert all(F(x["P"][s][b][j])==surv[s][b]*reset[b][j] for j in range(d)) and 0<surv[s][b]<1
    eps=F(x["sensor_noise_numerator"],64)
    probs=[];c=[];s=[]
    for prev in range(a+1):
        masses=list(map(F,x["prior"][:-1])) if prev==a else reset[prev]
        raw=x["Q0"] if prev==a else x["Q"][prev]
        for z in range(k):
            w=[p*((1-eps)*F(row[z])+eps/k) for p,row in zip(masses,raw)]
            h=sum(w);assert h>0
            probs.append(h)
            c.append([sum(w[j]*F(x["cost"][j][b]) for j in range(d))/h for b in range(a)])
            s.append([sum(w[j]*surv[j][b] for j in range(d))/h for b in range(a)])
    return probs,c,s

def linear(mat,rhs):
    m=len(rhs);rows=[list(z)+[v] for z,v in zip(mat,rhs)]
    for j in range(m):
        i=next(i for i in range(j,m) if rows[i][j])
        rows[i],rows[j]=rows[j],rows[i];pivot=rows[j][j]
        rows[j]=[y/pivot for y in rows[j]]
        for i in range(m):
            if i!=j:
                fac=rows[i][j];rows[i]=[s-fac*t for s,t in zip(rows[i],rows[j])]
    return [r[-1] for r in rows]
def advance(x,history):
    p,c,s=compile_data(x);a=x["actions"];k=x["signals"]
    def bell(g):
        Q=[[cv+sv*gv for cv,sv,gv in zip(cr,sr,g)] for cr,sr in zip(c,s)]
        pi=[min(range(a),key=row.__getitem__) for row in Q]
        v=[r[b] for r,b in zip(Q,pi)]
        return pi,v,[sum(p[i*k+j]*v[i*k+j] for j in range(k)) for i in range(a)]
    g=[F(0)]*a;policies=[]
    for _ in range(x["depth"]):
        pi,v,g=bell(g);policies.append(pi)
    val=sum(p[-k+i]*v[-k+i] for i in range(k))
    # Exact discounted-by-survival policy iteration for the untruncated original.
    for _ in range(100):
        mat=[[F(i==j) for j in range(a)] for i in range(a)];rhs=[F(0)]*a
        for i in range(a):
            for j in range(k):
                h=i*k+j;b=pi[h];rhs[i]+=p[h]*c[h][b];mat[i][b]-=p[h]*s[h][b]
        g=linear(mat,rhs);pi,v,new=bell(g)
        if g==new:break
    else:raise ValueError("Stationary Bellman checks did not close")
    inf=sum(p[-k+i]*v[-k+i] for i in range(k))
    return dict(operation="finish",result=dict(value=float(val),sense="min",claim="finite_optimal",lower_bound=float(val),upper_bound=float(val),
        witness=dict(by_remaining_stages=policies,finite_exact=str(val),infinite_policy=pi,infinite_exact=str(inf),infinite_reset_values=list(map(str,g))),
        proof="Conditional on continuing, the active-state posterior depends just on last action and signal. Vanishing costs in the closed state make the lost survival factor multiplicative. Exact backward induction solves all observable histories. The separate stationary Bellman solution has uniqueness by strict contraction."))

